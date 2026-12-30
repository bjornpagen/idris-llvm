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
import Core.TT.Var
import Core.TTC
import Data.Buffer
import Data.DPair
import Data.List
import Data.List1
import Data.List.Elem
import Data.List.HasLength
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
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
decEqFnInfo : (a, b : FnInfo) -> Dec (a = b)
decEqFnInfo (MkFnInfo i1 n1 p1 r1) (MkFnInfo i2 n2 p2 r2) =
  case (decEq i1 i2, decEq n1 n2, decEqParamList p1 p2, decEqTy r1 r2) of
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
Eq (ConsOrder ar) where
  ListOrder  == ListOrder  = True
  BeforeType == BeforeType = True
  BeforeHead == BeforeHead = True
  BeforeTail == BeforeTail = True
  _ == _ = False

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
Eq BoundaryDirection where
  ToCarrier   == ToCarrier   = True
  FromCarrier == FromCarrier = True
  _ == _ = False

public export
operandIndex : BoundaryDirection -> Nat
operandIndex ToCarrier = 2
operandIndex FromCarrier = 1

public export
data CallDest = DestExpr | DestTail

public export
Eq CallDest where
  DestExpr == DestExpr = True
  DestTail == DestTail = True
  _ == _ = False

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

export
seqListN : Name
seqListN = NS basicsNS (knownUN KList)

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

||| Sealed witness tying a `Name` to the exact resolved `Declaration w gd` in `CheckedWorld w`.
export
data NamedDecl : (0 w : CheckedWorld) -> (0 nm : Name) ->
                 {0 gd : GlobalDef} -> (0 decl : Declaration w gd) -> Type where
  MkNamedDecl : NamedDecl w nm decl

||| Sealed sequence-to-List representation certificate tied to a checked world
||| and exact declaration handle (`DeclHandle w`, never display-name `Eq`).
||| Constructor is private: issued solely by `startSealSequenceRep`.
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
    go σ@_ (As _ _ _ p) = go σ p
    go σ@_ (Bind _ _ (Let _ _ val _) sc) = go (instantiateAll σ val :: σ) sc
    go σ@_ tm = instantiateAll σ tm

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

public export
data ClosureStep : (0 w : CheckedWorld) -> (0 roots : List (DeclHandle w)) -> Type where
  ClosureTrusted  : ProofClosureLedger w -> TrustedClosure w roots -> ClosureStep w roots
  ClosureRejected : ProofClosureLedger w -> Name -> ClosureStep w roots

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

-- `Idris.Snapshot.loadRoot` settles `totality.isTerminating` on `TCon`, `DCon`,
-- and `PMDef` before freezing `CheckedWorld`; residual `Unchecked` fails closed.
seqCheckDefStatus : GlobalDef -> Bool
seqCheckDefStatus gd = case gd.definition of
  PMDef {} => case (gd.totality.isCovering, gd.refersToM, gd.totality.isTerminating) of
    (IsCovering, Just _, IsTerminating) => True
    _ => False
  TCon {} => case gd.totality.isTerminating of
    IsTerminating => True
    _ => False
  DCon {} => isTrustedTotal gd
  Builtin op => primIsPureTotal op && isTrustedTotal gd
  _ => False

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
        True <- pure (seqCheckDefStatus gd)
          | False => pure (ClosureRejected (rejectOnly ledger h) fullN)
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

||| Start the sole world-indexed synchronous proof-closure audit.
export
startProofClosure : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) ->
                    ProofClosureLedger w -> (roots : List (DeclHandle w)) ->
                    Core (ClosureStep w roots)
startProofClosure w ledger@(MkClosureLedger settled) roots =
  walkClosure w ledger (worldSlotCount w) roots settled

public export
data SeqSealStep : (0 w : CheckedWorld) -> (0 fam : DeclHandle w) -> Type where
  SeqNotApplicable : ProofClosureLedger w -> SeqSealStep w fam
  SeqSealed        : ProofClosureLedger w -> CertifiedSequence w fam -> SeqSealStep w fam
  SeqRejected      : ProofClosureLedger w -> RepReject -> SeqSealStep w fam

wrapSeqClosure : {0 w : CheckedWorld} -> {0 fam : DeclHandle w} -> {0 roots : List (DeclHandle w)} ->
                 Digest -> Name -> Name -> ConsShape 4 -> CarrierInfo -> Name ->
                 ClosureStep w roots -> SeqSealStep w fam
wrapSeqClosure fk en z shape carrier _ (ClosureTrusted ledger' _) =
  SeqSealed ledger' (MkCertifiedSequence (Realization fk en z shape carrier))
wrapSeqClosure _ _ _ _ _ f (ClosureRejected ledger' _) =
  SeqRejected ledger' (RejUntrustedFamily f)

||| Sole issuer of `CertifiedSequence`: resolves constructors, ALL owner-module
||| eliminator candidates, `Prelude.Basics.List` carrier, and the shared
||| `ProofClosureLedger` strictly from `(w, tdecl)`. Unrelated ordinary families
||| return `SeqNotApplicable` with 0 proof-closure visits.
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
||| produced instructions (`nd` in `fg.nodes`, carrying optional `InstField`
||| slot so sibling fields never conflate), and tail-position exits (`rgn.term`).
public export
data OccurrenceKind
  = OccFormal RegionId UOpId
  | OccNode RegionId UOpId (Maybe Nat)
  | OccTailExit RegionId UOpId

public export
Eq OccurrenceKind where
  OccFormal r1 u1    == OccFormal r2 u2    = r1 == r2 && u1 == u2
  OccNode r1 u1 f1   == OccNode r2 u2 f2   = r1 == r2 && u1 == u2 && f1 == f2
  OccTailExit r1 u1  == OccTailExit r2 u2  = r1 == r2 && u1 == u2
  _ == _ = False

public export
nodeFieldSlot : Instruction -> Maybe Nat
nodeFieldSlot (InstField _ _ fidx) = Just fidx
nodeFieldSlot _                    = Nothing

||| Licensed crossing subject bound to every lowered occurrence.
public export
record CarrierSubject where
  constructor MkCarrierSubject
  subjProducer     : Digest
  subjFamily       : Digest
  subjSubstitution : Digest
  subjOrder        : ConsOrder 4
  subjDirection    : BoundaryDirection
  subjTy           : Ty

public export
Eq CarrierSubject where
  a == b = a.subjProducer == b.subjProducer
        && a.subjFamily == b.subjFamily
        && a.subjSubstitution == b.subjSubstitution
        && a.subjOrder == b.subjOrder
        && a.subjDirection == b.subjDirection
        && a.subjTy == b.subjTy

||| Exact lowered occurrence origin carried from `Front.Builder` through
||| admission, serialization, and changed-body transport.
public export
record OccurrenceOrigin where
  constructor MkOccurrenceOrigin
  occFn      : FnId
  occRegion  : RegionId
  occOrdinal : Nat
  occDepth   : Nat
  occLoc     : Loc
  occSubject : CarrierSubject
  occDest    : CallDest
  occKind    : OccurrenceKind

public export
Eq OccurrenceOrigin where
  a == b = a.occFn == b.occFn
        && a.occRegion == b.occRegion
        && a.occOrdinal == b.occOrdinal
        && a.occDepth == b.occDepth
        && a.occLoc == b.occLoc
        && a.occSubject == b.occSubject
        && a.occDest == b.occDest
        && a.occKind == b.occKind

public export
occOperand : OccurrenceOrigin -> UOpId
occOperand orig = case orig.occKind of
  OccFormal _ u    => u
  OccNode _ u _    => u
  OccTailExit _ u  => u

public export
occField : OccurrenceOrigin -> Maybe Nat
occField orig = case orig.occKind of
  OccNode _ _ f => f
  _             => Nothing

||| Validate that an `OccurrenceOrigin` matches its owning `FnGraph`: exact
||| `fnId`, destination (`DestExpr` vs `DestTail`), defining region, lowered
||| type, and optional `InstField` slot.
public export
validOccurrence : FnGraph -> OccurrenceOrigin -> Bool
validOccurrence fg orig =
  fg.fnId == orig.occFn && case orig.occKind of
    OccFormal r u =>
      orig.occDest == DestExpr &&
      any (\rgn => rgn.rgnId == r && any (\a => a.argId == u && a.argTy == orig.occSubject.subjTy) rgn.args) fg.regions
    OccNode r u mField =>
      orig.occDest == DestExpr &&
      any (\nd => nd.nodeId == u && nd.home == r && nd.ty == orig.occSubject.subjTy && nodeFieldSlot nd.instr == mField) fg.nodes
    OccTailExit r u =>
      orig.occDest == DestTail &&
      any (\rgn => rgn.rgnId == r && rgn.term == u) fg.regions &&
      any (\nd => nd.nodeId == u && nd.home == r) fg.nodes

export
data CarrierOutcome : Type where
  Kept : (origin : OccurrenceOrigin) ->
         {0 actuals : List (Term vs)} -> {0 bindings : LocalEnv vs} ->
         (0 license : Crossing w gd actuals) -> CarrierOutcome

-- The prefix ends at the reserved ordinal. Its operand starts immediately
-- after it, even when both select the same value or tail terminator.
data UseSpan : (0 lo, hi : Nat) -> Type where
  NoUses : UseSpan i i
  NestedUse : (i : Nat) -> UseSpan lo i -> CarrierOutcome -> UseSpan start hi ->
              (0 adjacent : start = S i) -> UseSpan lo hi

data Reservations : Type where
  Span : (lo, hi : Nat) -> UseSpan lo hi -> Reservations

orderedUses : UseSpan lo hi -> List CarrierOutcome -> List CarrierOutcome
orderedUses NoUses rest = rest
orderedUses (NestedUse _ prior site nested _) rest =
  orderedUses prior (site :: orderedUses nested rest)

export
carrierOrigin : CarrierOutcome -> OccurrenceOrigin
carrierOrigin (Kept orig _) = orig

export
relocateCarrier : FnId -> CarrierOutcome -> CarrierOutcome
relocateCarrier f (Kept orig {actuals} {bindings} lic) =
  Kept ({ occFn := f } orig) {actuals} {bindings} lic

export
carrierBytes : CarrierOutcome -> List Bits8
carrierBytes (Kept orig _) =
  let subj = orig.occSubject
  in encodeId orig.occFn ++ encodeId orig.occRegion ++
     encodeNat orig.occOrdinal ++ encodeNat orig.occDepth ++ encodeLoc orig.occLoc ++
     digest subj.subjProducer ++ digest subj.subjFamily ++ digest subj.subjSubstitution ++
     [order subj.subjOrder, cast (operandIndex subj.subjDirection),
      case orig.occDest of DestExpr => 0; DestTail => 1] ++
     encodeTy subj.subjTy ++ encOcc orig.occKind
  where
    encOcc : OccurrenceKind -> List Bits8
    encOcc (OccFormal dr u) = 0 :: encodeId dr ++ encodeId u
    encOcc (OccNode dr u Nothing) = 1 :: encodeId dr ++ encodeId u ++ [0]
    encOcc (OccNode dr u (Just fidx)) = 1 :: encodeId dr ++ encodeId u ++ (1 :: encodeNat fidx)
    encOcc (OccTailExit dr u) = 2 :: encodeId dr ++ encodeId u
    order : ConsOrder 4 -> Bits8
    order BeforeType = 0
    order BeforeHead = 1
    order BeforeTail = 2
    digest : Digest -> List Bits8
    digest d = let (a,b,c,e) = toWordsLE d in concatMap encodeBits64LE [a,b,c,e]

export
allValidUses : FnGraph -> List CarrierOutcome -> Bool
allValidUses graph = all (validOccurrence graph . carrierOrigin)

rebindOutcomeKind : OccurrenceKind -> CarrierOutcome -> CarrierOutcome
rebindOutcomeKind k (Kept orig {actuals} {bindings} lic) =
  Kept ({ occKind := k } orig) {actuals} {bindings} lic

lookupArgIn : FnGraph -> RegionId -> UOpId -> Maybe BlockArg
lookupArgIn fg r u = lookupRegion r fg.regions >>= find (\a => a.argId == u) . (.args)

lookupNodeIn : FnGraph -> RegionId -> UOpId -> Maybe UOpNode
lookupNodeIn fg r u = find (\nd => nd.nodeId == u && nd.home == r) fg.nodes

||| Exact site identity between `before` and `after`: formal, node (incl.
||| `instr`, `src`, `ty`, `home`, `nodeFieldSlot`), or tail exit is unchanged.
public export
sitePreserved : FnGraph -> FnGraph -> OccurrenceKind -> Bool
sitePreserved before after (OccFormal r u) =
  case (lookupArgIn before r u, lookupArgIn after r u) of
    (Just a, Just b) => a == b
    _ => False
sitePreserved before after (OccNode r u f) =
  case (lookupNodeIn before r u, lookupNodeIn after r u) of
    (Just nb, Just na) => nodeFieldSlot nb.instr == f && nb == na
    _ => False
sitePreserved before after (OccTailExit r u) =
  case (lookupRegion r before.regions, lookupRegion r after.regions,
        lookupNodeIn before r u, lookupNodeIn after r u) of
    (Just rb, Just ra, Just nb, Just na) => rb.term == u && ra.term == u && nb == na
    _ => False

||| True when `u` is still referenced as an operand or terminator in `after`.
public export
operandReferenced : FnGraph -> UOpId -> Bool
operandReferenced after u =
  any (\nd => elem u nd.src) after.nodes || any (\r => r.term == u) after.regions

nodeRelocated : (FnId -> Either WireError FnId) -> UOpNode -> UOpNode -> Bool
nodeRelocated place nb na = case directCall nb of
  Nothing => nb == na
  Just ct => case place ct.callee of
    Right cal' => na == retargetCall nb cal' nb.src
    Left _ => False

||| Exact site identity under function-ID relocation `place`.
public export
siteRelocated : (FnId -> Either WireError FnId) -> FnGraph -> FnGraph -> OccurrenceKind -> Bool
siteRelocated _ before after (OccFormal r u) =
  case (lookupArgIn before r u, lookupArgIn after r u) of
    (Just a, Just b) => a == b
    _ => False
siteRelocated place before after (OccNode r u f) =
  case (lookupNodeIn before r u, lookupNodeIn after r u) of
    (Just nb, Just na) => nodeFieldSlot nb.instr == f && nodeRelocated place nb na
    _ => False
siteRelocated place before after (OccTailExit r u) =
  case (lookupRegion r before.regions, lookupRegion r after.regions,
        lookupNodeIn before r u, lookupNodeIn after r u) of
    (Just rb, Just ra, Just nb, Just na) =>
      rb.term == u && ra.term == u && nodeRelocated place nb na
    _ => False

||| Disjoint per-occurrence fate across a changed-body graph edit.
||| `UseSurvived` cannot rewrite a site, `UseReplaced` cannot be a no-op, and
||| `UseCloned` requires at least two distinct output sites.
public export
data UseFate
  = UseSurvived
  | UseReplaced OccurrenceKind
  | UseCloned OccurrenceKind OccurrenceKind (List OccurrenceKind)
  | UseEliminated

public export
Eq UseFate where
  UseSurvived == UseSurvived = True
  UseReplaced a == UseReplaced b = a == b
  UseCloned a1 a2 as == UseCloned b1 b2 bs = a1 == b1 && a2 == b2 && as == bs
  UseEliminated == UseEliminated = True
  _ == _ = False

public export
data TransportError
  = ErrWrongFn FnId FnId
  | ErrInvalidBefore OccurrenceOrigin
  | ErrMissingOrigin FnId RegionId Nat
  | ErrUnexpectedOrigin FnId RegionId Nat
  | ErrOriginMismatch OccurrenceOrigin OccurrenceOrigin
  | ErrInvalidAfter OccurrenceOrigin
  | ErrLiveEliminated OccurrenceOrigin
  | ErrDuplicateClone OccurrenceOrigin OccurrenceKind
  | ErrNotSurvived OccurrenceOrigin
  | ErrNotReplaced OccurrenceOrigin OccurrenceKind
  | ErrDuplicateOrigin OccurrenceOrigin

public export
Eq TransportError where
  ErrWrongFn a1 b1             == ErrWrongFn a2 b2             = a1 == a2 && b1 == b2
  ErrInvalidBefore a           == ErrInvalidBefore b           = a == b
  ErrMissingOrigin f1 r1 i1    == ErrMissingOrigin f2 r2 i2    = f1 == f2 && r1 == r2 && i1 == i2
  ErrUnexpectedOrigin f1 r1 i1 == ErrUnexpectedOrigin f2 r2 i2 = f1 == f2 && r1 == r2 && i1 == i2
  ErrOriginMismatch a1 b1      == ErrOriginMismatch a2 b2      = a1 == a2 && b1 == b2
  ErrInvalidAfter a            == ErrInvalidAfter b            = a == b
  ErrLiveEliminated a          == ErrLiveEliminated b          = a == b
  ErrDuplicateClone a1 k1      == ErrDuplicateClone a2 k2      = a1 == a2 && k1 == k2
  ErrNotSurvived a             == ErrNotSurvived b             = a == b
  ErrNotReplaced a1 k1         == ErrNotReplaced a2 k2         = a1 == a2 && k1 == k2
  ErrDuplicateOrigin a         == ErrDuplicateOrigin b         = a == b
  _ == _ = False

public export
Show TransportError where
  show (ErrWrongFn b a) = "occurrence transport fn mismatch: before=" ++ show b ++ ", after=" ++ show a
  show (ErrInvalidBefore o) = "invalid source occurrence at ord " ++ show o.occOrdinal
  show (ErrMissingOrigin f r i) = "missing fate for occurrence " ++ show (f, r, i)
  show (ErrUnexpectedOrigin f r i) = "unexpected fate for occurrence " ++ show (f, r, i)
  show (ErrOriginMismatch exp got) = "occurrence mismatch at ord " ++ show exp.occOrdinal ++ " (got " ++ show got.occOrdinal ++ ")"
  show (ErrInvalidAfter o) = "invalid transported occurrence at ord " ++ show o.occOrdinal
  show (ErrLiveEliminated o) = "eliminated occurrence still live at ord " ++ show o.occOrdinal
  show (ErrDuplicateClone o _) = "duplicate clone site at ord " ++ show o.occOrdinal
  show (ErrNotSurvived o) = "surviving occurrence changed or missing at ord " ++ show o.occOrdinal
  show (ErrNotReplaced o _) = "replaced occurrence unchanged at ord " ++ show o.occOrdinal
  show (ErrDuplicateOrigin o) = "duplicate occurrence origin at ord " ++ show o.occOrdinal

OriginSiteKey : Type
OriginSiteKey = (RegionId, Nat, OccurrenceKind)

originSiteKey : OccurrenceOrigin -> OriginSiteKey
originSiteKey o = (o.occRegion, o.occOrdinal, o.occKind)

applyClonesE : (a -> OccurrenceOrigin) -> (OccurrenceKind -> a -> a) ->
               FnGraph -> a -> List OccurrenceKind -> List OriginSiteKey ->
               List OccurrenceKind -> Either TransportError (List a, List OriginSiteKey)
applyClonesE _ _ _ _ _ seenOut [] = Right ([], seenOut)
applyClonesE getOrig rebind after x localSeen seenOut (k :: ks) =
  let u = getOrig x in
  case elem k localSeen of
    True => Left (ErrDuplicateClone u k)
    False =>
      let x' = rebind k x
          o' = getOrig x'
          key' = originSiteKey o'
      in case validOccurrence after o' of
        False => Left (ErrInvalidAfter o')
        True => case elem key' seenOut of
          True => Left (ErrDuplicateOrigin o')
          False => case applyClonesE getOrig rebind after x (k :: localSeen) (key' :: seenOut) ks of
            Left err => Left err
            Right (rest, seenOut') => Right (x' :: rest, seenOut')

applyFateE : (a -> OccurrenceOrigin) -> (OccurrenceKind -> a -> a) ->
             FnGraph -> FnGraph -> a -> UseFate -> List OriginSiteKey ->
             Either TransportError (List a, List OriginSiteKey)
applyFateE getOrig _ before after x UseSurvived seenOut =
  let u = getOrig x
      key = originSiteKey u
  in case sitePreserved before after u.occKind && validOccurrence after u of
    False => Left (ErrNotSurvived u)
    True => case elem key seenOut of
      True => Left (ErrDuplicateOrigin u)
      False => Right ([x], key :: seenOut)
applyFateE getOrig rebind before after x (UseReplaced k') seenOut =
  let u = getOrig x in
  case k' == u.occKind && sitePreserved before after u.occKind of
    True => Left (ErrNotReplaced u k')
    False =>
      let x' = rebind k' x
          o' = getOrig x'
          key' = originSiteKey o'
      in case validOccurrence after o' of
        False => Left (ErrInvalidAfter o')
        True => case elem key' seenOut of
          True => Left (ErrDuplicateOrigin o')
          False => Right ([x'], key' :: seenOut)
applyFateE getOrig _ _ after x UseEliminated seenOut =
  let u = getOrig x in
  case not (validOccurrence after u) && not (operandReferenced after (occOperand u)) of
    True => Right ([], seenOut)
    False => Left (ErrLiveEliminated u)
applyFateE getOrig rebind _ after x (UseCloned k1 k2 ks) seenOut =
  applyClonesE getOrig rebind after x [] seenOut (k1 :: k2 :: ks)

transportEntriesGo : (a -> OccurrenceOrigin) -> (OccurrenceKind -> a -> a) ->
                     (before, after : FnGraph) -> List OriginSiteKey -> List OriginSiteKey ->
                     List a -> List (OccurrenceOrigin, UseFate) -> Either TransportError (List a)
transportEntriesGo _ _ _ _ _ _ [] [] = Right []
transportEntriesGo getOrig _ _ _ _ _ (x :: _) [] =
  let u = getOrig x in Left (ErrMissingOrigin u.occFn u.occRegion u.occOrdinal)
transportEntriesGo _ _ _ _ _ _ [] ((c, _) :: _) =
  Left (ErrUnexpectedOrigin c.occFn c.occRegion c.occOrdinal)
transportEntriesGo getOrig rebind before after seenIn seenOut (x :: xs) ((c, fate) :: fs) =
  let u = getOrig x
      key = originSiteKey u
  in case validOccurrence before u of
    False => Left (ErrInvalidBefore u)
    True => case elem key seenIn of
      True => Left (ErrDuplicateOrigin u)
      False => case c == u of
        False => Left (ErrOriginMismatch u c)
        True => case applyFateE getOrig rebind before after x fate seenOut of
          Left err => Left err
          Right (mapped, seenOut') =>
            case transportEntriesGo getOrig rebind before after (key :: seenIn) seenOut' xs fs of
              Left err => Left err
              Right rest => Right (mapped ++ rest)

||| Check and transport every licensed `CarrierOutcome` across one changed
||| function body in strict source order (preserving erased `Crossing` licenses).
export
transportBodyOutcomes : (before, after : FnGraph) -> List CarrierOutcome ->
                        List (OccurrenceOrigin, UseFate) -> Either TransportError (List CarrierOutcome)
transportBodyOutcomes before after usesBefore fates =
  case before.fnId == after.fnId of
    False => Left (ErrWrongFn before.fnId after.fnId)
    True => transportEntriesGo carrierOrigin rebindOutcomeKind before after [] [] usesBefore fates

rebindSite : OccurrenceKind -> OccurrenceOrigin -> OccurrenceOrigin
rebindSite k o = { occKind := k } o

||| Check and transport raw `OccurrenceOrigin`s across one changed function body
||| in strict source order (first failure reported first).
public export
transportBodyUses : (before, after : FnGraph) -> List OccurrenceOrigin ->
                    List (OccurrenceOrigin, UseFate) -> Either TransportError (List OccurrenceOrigin)
transportBodyUses before after usesBefore fates =
  case before.fnId == after.fnId of
    False => Left (ErrWrongFn before.fnId after.fnId)
    True => transportEntriesGo id rebindSite before after [] [] usesBefore fates

relocateOutcomesGo : (FnId -> Either WireError FnId) -> (before, after : FnGraph) ->
                     List OriginSiteKey -> List CarrierOutcome -> Either TransportError (List CarrierOutcome)
relocateOutcomesGo _ _ _ _ [] = Right []
relocateOutcomesGo place before after seen (u :: us) =
  let orig = carrierOrigin u
      key = originSiteKey orig
  in case elem key seen of
    True => Left (ErrDuplicateOrigin orig)
    False => case validOccurrence before orig of
      False => Left (ErrInvalidBefore orig)
      True => case siteRelocated place before after orig.occKind of
        False => Left (ErrNotSurvived orig)
        True =>
          let u' = relocateCarrier after.fnId u
              orig' = carrierOrigin u'
          in case validOccurrence after orig' of
            False => Left (ErrInvalidAfter orig')
            True => case relocateOutcomesGo place before after (key :: seen) us of
              Left err => Left err
              Right rest => Right (u' :: rest)

||| Relocate licensed `CarrierOutcome`s across a function-ID numbering pass,
||| checking exact site identity (with `directCall`s rewritten via `place`).
export
relocateBodyOutcomes : (FnId -> Either WireError FnId) -> (before, after : FnGraph) ->
                       List CarrierOutcome -> Either TransportError (List CarrierOutcome)
relocateBodyOutcomes place before after usesBefore =
  case place before.fnId of
    Right f =>
      if f == after.fnId
        then relocateOutcomesGo place before after [] usesBefore
        else Left (ErrWrongFn before.fnId after.fnId)
    Left _ => Left (ErrWrongFn before.fnId after.fnId)

0 allAppend : {0 p : a -> Bool} -> (xs, ys : List a) ->
              all p xs = True -> all p ys = True -> all p (xs ++ ys) = True
allAppend [] _ _ py = py
allAppend (x :: xs) ys px py with (p x) proof hx
  _ | True  = allAppend xs ys px py
  _ | False = absurd px

0 applyClonesEValid : (getOrig : a -> OccurrenceOrigin) -> (rebind : OccurrenceKind -> a -> a) ->
                      (after : FnGraph) -> (x : a) -> (localSeen : List OccurrenceKind) ->
                      (seenOut : List OriginSiteKey) -> (ks : List OccurrenceKind) ->
                      (out : List a) -> (seenOut' : List OriginSiteKey) ->
                      applyClonesE getOrig rebind after x localSeen seenOut ks = Right (out, seenOut') ->
                      all (validOccurrence after . getOrig) out = True
applyClonesEValid _ _ _ _ _ _ [] _ _ Refl = Refl
applyClonesEValid getOrig rebind after x localSeen seenOut (k :: ks) out seenOut' eq
    with (elem k localSeen)
  _ | True = absurd eq
  _ | False with (validOccurrence after (getOrig (rebind k x))) proof hv
    _ | False = absurd eq
    _ | True with (elem (originSiteKey (getOrig (rebind k x))) seenOut)
      _ | True = absurd eq
      _ | False with (applyClonesE getOrig rebind after x (k :: localSeen) (originSiteKey (getOrig (rebind k x)) :: seenOut) ks) proof hr
        _ | Left _ = absurd eq
        _ | Right (rest, s') = case eq of
            Refl => rewrite hv in applyClonesEValid getOrig rebind after x (k :: localSeen)
                                    (originSiteKey (getOrig (rebind k x)) :: seenOut) ks rest s' hr

0 validConjunct : (x, y : Bool) -> (x && y) = True -> y = True
validConjunct False _ Refl impossible
validConjunct True _ eq = eq

0 applyFateEValid : (getOrig : a -> OccurrenceOrigin) -> (rebind : OccurrenceKind -> a -> a) ->
                    (before, after : FnGraph) -> (x : a) -> (fate : UseFate) ->
                    (seenOut : List OriginSiteKey) -> (out : List a) -> (seenOut' : List OriginSiteKey) ->
                    applyFateE getOrig rebind before after x fate seenOut = Right (out, seenOut') ->
                    all (validOccurrence after . getOrig) out = True
applyFateEValid getOrig _ before after x UseSurvived seenOut out seenOut' eq
    with (sitePreserved before after (getOrig x).occKind && validOccurrence after (getOrig x)) proof hok
  _ | False = absurd eq
  _ | True with (elem (originSiteKey (getOrig x)) seenOut)
    _ | True = absurd eq
    _ | False = case eq of
        Refl => rewrite validConjunct (sitePreserved before after (getOrig x).occKind) (validOccurrence after (getOrig x)) hok in Refl
applyFateEValid getOrig rebind before after x (UseReplaced k') seenOut out seenOut' eq
    with (k' == (getOrig x).occKind && sitePreserved before after (getOrig x).occKind)
  _ | True = absurd eq
  _ | False with (validOccurrence after (getOrig (rebind k' x))) proof hv
    _ | False = absurd eq
    _ | True with (elem (originSiteKey (getOrig (rebind k' x))) seenOut)
      _ | True = absurd eq
      _ | False = case eq of
          Refl => rewrite hv in Refl
applyFateEValid getOrig _ _ after x UseEliminated seenOut out seenOut' eq
    with (not (validOccurrence after (getOrig x)) && not (operandReferenced after (occOperand (getOrig x))))
  _ | False = absurd eq
  _ | True = case eq of
      Refl => Refl
applyFateEValid getOrig rebind _ after x (UseCloned k1 k2 ks) seenOut out seenOut' eq =
  applyClonesEValid getOrig rebind after x [] seenOut (k1 :: k2 :: ks) out seenOut' eq

0 transportEntriesValid : (getOrig : a -> OccurrenceOrigin) -> (rebind : OccurrenceKind -> a -> a) ->
                          (before, after : FnGraph) ->
                          (seenIn, seenOut : List OriginSiteKey) ->
                          (xs : List a) -> (fs : List (OccurrenceOrigin, UseFate)) ->
                          (out : List a) ->
                          transportEntriesGo getOrig rebind before after seenIn seenOut xs fs = Right out ->
                          all (validOccurrence after . getOrig) out = True
transportEntriesValid _ _ _ _ _ _ [] [] _ Refl = Refl
transportEntriesValid _ _ _ _ _ _ (_ :: _) [] _ eq = absurd eq
transportEntriesValid _ _ _ _ _ _ [] ((_, _) :: _) _ eq = absurd eq
transportEntriesValid getOrig rebind before after seenIn seenOut (x :: xs) ((c, fate) :: fs) out eq
    with (validOccurrence before (getOrig x))
  _ | False = absurd eq
  _ | True with (elem (originSiteKey (getOrig x)) seenIn)
    _ | True = absurd eq
    _ | False with (c == getOrig x)
      _ | False = absurd eq
      _ | True with (applyFateE getOrig rebind before after x fate seenOut) proof hm
        _ | Left _ = absurd eq
        _ | Right (mapped, seenOut') with (transportEntriesGo getOrig rebind before after (originSiteKey (getOrig x) :: seenIn) seenOut' xs fs) proof hr
          _ | Left _ = absurd eq
          _ | Right rest = case eq of
              Refl => allAppend mapped rest
                        (applyFateEValid getOrig rebind before after x fate seenOut mapped seenOut' hm)
                        (transportEntriesValid getOrig rebind before after (originSiteKey (getOrig x) :: seenIn) seenOut' xs fs rest hr)

export
0 transportBodyUsesValid : (before, after : FnGraph) ->
                         (usesBefore : List OccurrenceOrigin) ->
                         (fates : List (OccurrenceOrigin, UseFate)) ->
                         (usesAfter : List OccurrenceOrigin) ->
                         transportBodyUses before after usesBefore fates = Right usesAfter ->
                         all (validOccurrence after) usesAfter = True
transportBodyUsesValid before after usesBefore fates usesAfter eq with (before.fnId == after.fnId)
  _ | False = absurd eq
  _ | True  = transportEntriesValid id rebindSite before after [] [] usesBefore fates usesAfter eq

||| Sealed evidence carrying licensed `CarrierOutcome`s across body identity,
||| function-ID relocation, single-step checked edits, and sequential composition.
||| Constructors are private: every transition must be produced by an authorized
||| editor below.
export
data CarriedUses : (0 before, after : FnGraph) ->
                   (0 usesBefore, usesAfter : List CarrierOutcome) -> Type where
  UsesUnchanged : (0 same : after = before) ->
                  CarriedUses before after uses uses
  UsesRelocated : (0 place : FnId -> Either WireError FnId) ->
                  (0 exact : relocateBodyOutcomes place before after usesBefore = Right usesAfter) ->
                  CarriedUses before after usesBefore usesAfter
  UsesEdited    : (0 fates : List (OccurrenceOrigin, UseFate)) ->
                  (0 exact : transportBodyOutcomes before after usesBefore fates = Right usesAfter) ->
                  CarriedUses before after usesBefore usesAfter
  UsesChained   : CarriedUses f g u0 u1 -> CarriedUses g h u1 u2 ->
                  CarriedUses f h u0 u2

export
0 chainCarried : CarriedUses f g u0 u1 -> CarriedUses g h u1 u2 -> CarriedUses f h u0 u2
chainCarried = UsesChained

authorizeBodyEdit : (before, after : FnGraph) -> (usesBefore : List CarrierOutcome) ->
                    (fates : List (OccurrenceOrigin, UseFate)) ->
                    Either TransportError (u1 : List CarrierOutcome ** CarriedUses before after usesBefore u1)
authorizeBodyEdit before after usesBefore fates with (transportBodyOutcomes before after usesBefore fates) proof eq
  _ | Left err = Left err
  _ | Right u1 = Right (u1 ** UsesEdited fates eq)

export
relocateBodyEdit : (place : FnId -> Either WireError FnId) -> (before, after : FnGraph) ->
                   (usesBefore : List CarrierOutcome) ->
                   Either TransportError (u1 : List CarrierOutcome ** CarriedUses before after usesBefore u1)
relocateBodyEdit place before after usesBefore with (relocateBodyOutcomes place before after usesBefore) proof eq
  _ | Left err = Left err
  _ | Right u1 = Right (u1 ** UsesRelocated place eq)

||| Single-pass node-annotation authorization: reuses the already-built `after`
||| graph instead of allocating a second `{ nodes $= map adjust } before` copy.
export
authorizeAnnotatedEdit : (before, after : FnGraph) -> (usesBefore : List CarrierOutcome) ->
                         Either TransportError (u1 : List CarrierOutcome ** CarriedUses before after usesBefore u1)
authorizeAnnotatedEdit before after usesBefore =
  let fates = map (\u => let o = carrierOrigin u
                         in (o, if sitePreserved before after o.occKind then UseSurvived else UseReplaced o.occKind))
                  usesBefore
  in authorizeBodyEdit before after usesBefore fates

public export
substituteFates : (a -> OccurrenceOrigin) -> (oldKind, newKind : OccurrenceKind) ->
                  List a -> List (OccurrenceOrigin, UseFate)
substituteFates getOrig oldKind newKind =
  map (\x => let o = getOrig x in (o, if o.occKind == oldKind then UseReplaced newKind else UseSurvived))

public export
cloneFates : (a -> OccurrenceOrigin) -> (srcKind, k1, k2 : OccurrenceKind) -> List OccurrenceKind ->
             List a -> List (OccurrenceOrigin, UseFate)
cloneFates getOrig srcKind k1 k2 ks =
  map (\x => let o = getOrig x in (o, if o.occKind == srcKind then UseCloned k1 k2 ks else UseSurvived))

-- Shared pure `Constant` -> normalized `ConstVal` conversion.
-- Only `Db` requires buffer bit conversion (`encodeDoubleBits`).
public export
normConstVal : ConstVal -> ConstVal
normConstVal (CBits w s n) = CBits w s (maskBits w n)
normConstVal cv            = cv

public export
constToNormUOp : Constant -> Maybe ConstVal
constToNormUOp (I n)   = Just (normConstVal (CBits W64 Signed (cast n)))
constToNormUOp (I8 n)  = Just (normConstVal (CBits W8 Signed (cast n)))
constToNormUOp (I16 n) = Just (normConstVal (CBits W16 Signed (cast n)))
constToNormUOp (I32 n) = Just (normConstVal (CBits W32 Signed (cast n)))
constToNormUOp (I64 n) = Just (normConstVal (CBits W64 Signed (cast n)))
constToNormUOp (B8 n)  = Just (normConstVal (CBits W8 Unsigned (cast n)))
constToNormUOp (B16 n) = Just (normConstVal (CBits W16 Unsigned (cast n)))
constToNormUOp (B32 n) = Just (normConstVal (CBits W32 Unsigned (cast n)))
constToNormUOp (B64 n) = Just (normConstVal (CBits W64 Unsigned (cast n)))
constToNormUOp (BI n)  = Just (CBig n)
constToNormUOp (Ch ch) = Just (CChar ch)
constToNormUOp (Str s) = Just (CStr s)
constToNormUOp _       = Nothing

||| Canonical relation from a checked Idris `Constant` to the exact normalized
||| `ConstVal` emitted into `FnBuilder`. Closes signed/unsigned widths,
||| arbitrary integers, Unicode chars, exact strings, unit/type erasure, and
||| IEEE-754 `Double` bit patterns via sealed `DoubleBits`.
public export
data ConstLowering : (0 cst : Constant) -> (0 cv : ConstVal) -> Type where
  LowerPrimConst     : {0 cst : Constant} -> {0 cv : ConstVal} ->
                       (0 exact : constToNormUOp cst = Just cv) ->
                       ConstLowering cst cv
  LowerDoubleConst   : {0 d : Double} -> {0 bits : Bits64} ->
                       (0 bitsOk : DoubleBits d bits) ->
                       ConstLowering (Db d) (CF64 bits)
  LowerWorldConst    : ConstLowering WorldVal CUnit
  LowerPrimTypeConst : {0 pt : PrimType} -> ConstLowering (PrT pt) CUnit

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

public export
0 ExitPreserved : (m : CallDest) -> CallOut m -> CallOut m -> Type
ExitPreserved DestExpr _ _   = ()
ExitPreserved DestTail r1 r2 = Builtin.fst r1 = Builtin.fst r2

public export
selected : {0 args : List (Term vs)} -> Crossing w gd args -> Term vs
selected (Structural _ _ _ _ _ x _) = x

public export
reserve : FnBuilder -> FnBuilder
reserve b = let Span _ i _ = b.uses in { uses := Span (S i) (S i) NoUses } b

keepUse : (args : List (Term vs)) -> Crossing w gd args ->
          FC -> LocalEnv vs -> Ty -> FnBuilder -> Digest ->
          OccurrenceKind -> FnBuilder -> Either FrontErr FnBuilder
keepUse args permit@(Structural decl _ _ rep dir _ _) fc env ty b key occ out = do
  let Span lo i prior = b.uses
      loc = fcToLoc fc
  True <- pure (builderFn b == builderFn out && builderRegionId b == builderRegionId out)
    | False => Left (badOperand loc "carrier left its lexical region")
  let Span start hi nested = out.uses
  Yes adjacent <- pure (decNat start (S i))
    | No _ => Left (badOperand loc "carrier returned a different reservation")
  let orig = MkOccurrenceOrigin (builderFn b) (builderRegionId b) i (envSize env).size loc
                                (MkCarrierSubject (producerKey decl) rep.familyKey key rep.sourceCons.order dir ty)
                                (case occ of OccTailExit _ _ => DestTail; _ => DestExpr) occ
      site = Kept orig {actuals=args} {bindings=env} permit
  Right ({ uses := Span lo hi (NestedUse i prior site nested adjacent) } out)

discharge : (m : CallDest) -> (args : List (Term vs)) -> Crossing w gd args ->
            FC -> LocalEnv vs -> Ty -> FnBuilder -> Digest -> (result : CallOut m) ->
            Either FrontErr (Subset (CallOut m) (\out => ExitPreserved m out result))
discharge DestExpr args permit fc env ty b key (u, out) = do
  let loc = fcToLoc fc
  atSite loc (checkOperands out [u] [ty] "carrier")
  occ <- case binding out u of
           Just (Input defRgn arg) =>
             if arg.argTy == ty then Right (OccFormal defRgn u)
             else Left (badOperand loc "carrier formal type mismatch")
           Just (Defined nd) =>
             if nd.ty == ty then Right (OccNode nd.home u (nodeFieldSlot nd.instr))
             else Left (badOperand loc "carrier node type mismatch")
           Nothing => Left (badOperand loc "carrier operand is not bound in its region")
  out' <- keepUse args permit fc env ty b key occ out
  Right (Element (u, out') ())
discharge DestTail args permit fc env ty b key (exit, out) = do
  out' <- keepUse args permit fc env ty b key (OccTailExit (builderRegionId out) (nextId out)) out
  Right (Element (exit, out') Refl)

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
      unless (returnsFromFn b) $ Left (ErrBinding "tail call inside non-returning region")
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
      outcomes = orderedUses uses []
  Right (graph, sites, outcomes)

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
export bodySites : BuiltBody -> Sites
bodySites (Finalized _ _ sites _ _ _) = sites
export bodyUses : BuiltBody -> List CarrierOutcome
bodyUses (Finalized _ _ _ uses _ _) = uses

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
emitConst cv = emitPure (PKConst (normConstVal cv)) -- as the wire spells it

export
emitConstProof : (cv : ConstVal) -> (b0 : FnBuilder) ->
                 Subset (UOpId, FnBuilder) (\p => emitConst cv b0 = p)
emitConstProof cv b0 = Element (emitConst cv b0) Refl

||| Constant emitted on live `FnBuilder` `b0`, carrying its erased
||| `ConstLowering` and exact `emitConst` equality. Constructor is private so
||| callers cannot substitute a mismatched constant, operand, or builder.
export
data LoweredConst : (0 cst : Constant) -> (0 b0 : FnBuilder) -> Type where
  MkLoweredConst : {0 cst : Constant} -> {0 b0 : FnBuilder} ->
                   (val : ConstVal) -> (uid : UOpId) -> (next : FnBuilder) ->
                   (0 law : ConstLowering cst val) ->
                   (0 emitted : emitConst val b0 = (uid, next)) ->
                   LoweredConst cst b0

export
(.constVal) : LoweredConst cst b0 -> ConstVal
(.constVal) (MkLoweredConst v _ _ _ _) = v

export
(.constUid) : LoweredConst cst b0 -> UOpId
(.constUid) (MkLoweredConst _ u _ _ _) = u

export
(.constBuilder) : LoweredConst cst b0 -> FnBuilder
(.constBuilder) (MkLoweredConst _ _ b _ _) = b

export
0 (.constLaw) : (lc : LoweredConst cst b0) -> ConstLowering cst lc.constVal
(.constLaw) (MkLoweredConst _ _ _ law _) = law

export
0 (.constEmitted) : (lc : LoweredConst cst b0) -> emitConst lc.constVal b0 = (lc.constUid, lc.constBuilder)
(.constEmitted) (MkLoweredConst _ _ _ _ em) = em

export
emitLoweredConst : {0 cst : Constant} -> (cv : ConstVal) -> (0 law : ConstLowering cst cv) ->
                   (b0 : FnBuilder) -> LoweredConst cst b0
emitLoweredConst cv law b0 with (emitConst cv b0) proof eq
  _ | (u, b1) = MkLoweredConst cv u b1 law eq

||| Emit any non-`Double` checked constant with its canonical `ConstLowering`.
||| Returns `Nothing` only for `Db _` (which requires `encodeDoubleBits`).
export
emitStaticConst : (cst : Constant) -> (b0 : FnBuilder) -> Maybe (LoweredConst cst b0)
emitStaticConst WorldVal b0 = Just (emitLoweredConst CUnit LowerWorldConst b0)
emitStaticConst (PrT pt) b0 = Just (emitLoweredConst CUnit (LowerPrimTypeConst {pt}) b0)
emitStaticConst (Db _)   _  = Nothing
emitStaticConst cst      b0 with (constToNormUOp cst) proof eq
  _ | Just cv = Just (emitLoweredConst cv (LowerPrimConst eq) b0)
  _ | Nothing = Nothing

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

emitFinWrapChecked : Loc -> (raw : UOpId) -> (bnd : Integer) -> (b1 : FnBuilder) ->
                     (0 prf : FinBound b1 raw bnd) -> (ty : Ty) -> Either FrontErr (UOpId, FnBuilder)
emitFinWrapChecked loc raw _ b1 _ ty =
  case ty of
    TFin b => do
      (bits, b2) <- emitIntConvert loc (finBoundWidth b) Unsigned raw b1
      v <- resolveOperand loc b2 bits
      castValue loc CastBitcast ty v b2
    TInt v _ => emitIntConvert loc v Unsigned raw b1
    _ => Right (emitConst CUnit b1)

||| The sole constructor of a bounded `Fin` whose bound LLVM trusts. Requires
||| an unforgeable `FinBound` proof; narrows with a dominating guard whenever
||| `below > dstBnd` and emits zero guard when `below <= dstBnd`.
export
emitFinWrap : Loc -> (raw : UOpId) -> (below : Integer) -> (b0 : FnBuilder) ->
              (0 prf : FinBound b0 raw below) -> (ty : Ty) -> Either FrontErr (UOpId, FnBuilder)
emitFinWrap loc raw below b0 prf ty = do
  Just bnd <- pure (tyFinBound ty) | Nothing => Left (badOperand loc ("expected bounded Fin destination, got " ++ show ty))
  (b1 ** prf') <- emitBelow loc raw below b0 prf bnd
  emitFinWrapChecked loc raw (min below bnd) b1 prf' ty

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
      emitFinWrapChecked loc sumU dstBnd b4 prf dstTy

export total
finishSubProofB : (end : RegionEnd) -> Either FrontErr (Subset (RegionId, FnBuilder) (\p => finishSubRegion end = Right p))
finishSubProofB end = go (finishSubRegion end) Refl
  where
    go : (r : Either RegionError (RegionId, FnBuilder)) -> (0 eq : finishSubRegion end = r) ->
         Either FrontErr (Subset (RegionId, FnBuilder) (\p => finishSubRegion end = Right p))
    go (Left err) _  = Left (ErrInternal (builderFnName (snd end)) (Misbuilt (show err)))
    go (Right p)  eq = Right (Element p eq)

||| Proof tying a `Fin` zero/successor branch directly to the exact `emitConst`,
||| `emitPrimAlu AluEq`, zero and successor arm derivations, and `finishSubRegion` calls.
public export
data FinSwitchProof : (0 loc : Loc) -> (0 fv : FinVal) ->
                      (0 pZ : FnBuilder -> RegionEnd -> Type) ->
                      (0 pS : FinNonZeroVal -> RegionEnd -> Type) ->
                      (0 end : RegionEnd) -> Type where
  MkFinSwitchProof : {0 loc : Loc} -> {0 fv : FinVal} ->
                     {0 pZ : FnBuilder -> RegionEnd -> Type} ->
                     {0 pS : FinNonZeroVal -> RegionEnd -> Type} ->
                     {0 zU, isZ : UOpId} -> {0 b1, b2, b3, b4 : FnBuilder} ->
                     {0 zeroEnd, succEnd : RegionEnd} -> {0 zRgn, sRgn : RegionId} ->
                     {0 nz : FinNonZeroVal} ->
                     (0 zEm : emitConst (CBits fv.fvWidth Unsigned 0) fv.fvBuilder = (zU, b1)) ->
                     (0 eqOk : emitPrimAlu loc AluEq TBool [fv.fvRaw, zU] b1 = Right (isZ, b2)) ->
                     (0 zeroOk : pZ (enterArm b2) zeroEnd) ->
                     (0 zClose : finishSubRegion zeroEnd = Right (zRgn, b3)) ->
                     (0 nzBuilder : finNonZeroBuilder nz = enterArm b3) ->
                     (0 succOk : pS nz succEnd) ->
                     (0 sClose : finishSubRegion succEnd = Right (sRgn, b4)) ->
                     FinSwitchProof loc fv pZ pS (BranchOn isZ [(1, zRgn)] sRgn, b4)

||| Branch on `fv.fvRaw == 0`: grants a builder-tied `FinNonZeroVal` ONLY inside
||| the successor arm (never in the zero arm), reusing the exact same test.
export
emitFinZeroSuccSwitch : Monad m =>
  {0 pZ : FnBuilder -> RegionEnd -> Type} ->
  {0 pS : FinNonZeroVal -> RegionEnd -> Type} ->
  (loc : Loc) -> (fv : FinVal) ->
  (onZero : (bZ : FnBuilder) -> m (Either FrontErr (Subset RegionEnd (\e => pZ bZ e)))) ->
  (onSucc : (nz : FinNonZeroVal) -> m (Either FrontErr (Subset RegionEnd (\e => pS nz e)))) ->
  m (Either FrontErr (Subset RegionEnd (\e => FinSwitchProof loc fv pZ pS e)))
emitFinZeroSuccSwitch loc fv onZero onSucc =
  case emitConstProof (CBits fv.fvWidth Unsigned 0) fv.fvBuilder of
    Element (zU, b1) zEm =>
      case checkE (emitPrimAlu loc AluEq TBool [fv.fvRaw, zU] b1) of
        Left err => pure (Left err)
        Right (Element (isZ, b2) eqOk) => do
          Right (Element zeroEnd zeroOk) <- onZero (enterArm b2)
            | Left err => pure (Left err)
          case finishSubProofB zeroEnd of
            Left err => pure (Left err)
            Right (Element (zRgn, b3) zClose) => do
              Right (Element succEnd succOk) <- onSucc (MkFinNonZeroVal fv.fvRaw fv.fvWidth fv.fvBound (enterArm b3) MkFinBound)
                | Left err => pure (Left err)
              case finishSubProofB succEnd of
                Left err => pure (Left err)
                Right (Element (sRgn, b4) sClose) =>
                  pure (Right (Element (BranchOn isZ [(1, zRgn)] sRgn, b4)
                    (MkFinSwitchProof zEm eqOk zeroOk zClose Refl succOk sClose)))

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

-- Bulk projection consumes the layout once, including for large closure environments.
export
emitFields : Loc -> CtorInfo -> UOpId -> FnBuilder -> Either FrontErr (List (UOpId, Ty), FnBuilder)
emitFields loc ci cell b = do
  checkCell loc ci cell b
  Right (go 0 ci.fieldTys b)
  where
    go : Nat -> List Ty -> FnBuilder -> (List (UOpId, Ty), FnBuilder)
    go _ [] st = ([], st)
    go i (t :: ts) st =
      let (u, st1) = emitStmt (InstField ci.ctorSum ci.ctorId i) t [cell] st
          (us, st2) = go (S i) ts st1
      in ((u, t) :: us, st2)

export
emitTag : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitTag loc cell b = do
  TSum _ <- operandTy loc b cell | t => Left (badOperand loc ("tag of " ++ show t))
  Right (emitStmt InstTag (TInt W32 Unsigned) [cell] b)

guardTagIfNeeded : Loc -> Bool -> CtorInfo -> UOpId -> FnBuilder -> Either FrontErr FnBuilder
guardTagIfNeeded _   True  _  _    b = Right b
guardTagIfNeeded loc False ci cell b = do
  (actual, next) <- emitTag loc cell b
  let (expected, lit) = emitConst (CBits W32 Unsigned (cast ci.ctorId)) next
  snd <$> emitGuardVal GuardTag CrashPremiseFalse loc actual [expected] lit

||| Select a constructor (guarding the tag when non-sole) and project field `idx`.
export
emitSelectField : Loc -> (isSole : Bool) -> CtorInfo -> Nat -> UOpId -> FnBuilder ->
                  Either FrontErr (UOpId, FnBuilder)
emitSelectField loc isSole ci idx cell b =
  guardTagIfNeeded loc isSole ci cell b >>= emitField loc ci idx cell

||| Select and project a constructor payload (guarding the tag when non-sole).
export
emitSelectMember : Loc -> (isSole : Bool) -> CtorInfo -> UOpId -> FnBuilder ->
                   Either FrontErr (UOpId, FnBuilder)
emitSelectMember loc isSole ci cell b =
  if isNil ci.fieldTys
    then emitConst CUnit <$> guardTagIfNeeded loc isSole ci cell b
    else emitSelectField loc isSole ci 0 cell b

export
emitCon : Loc -> CtorInfo -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitCon loc ci fields b = do
  when ci.isImpossible $ Left (badOperand loc ("impossible constructor " ++ show ci.ctorName))
  atSite loc (checkOperands b fields ci.fieldTys (show ci.ctorName))
  Right $ case fields of
    [] => emitConst (CAtom ci.ctorSum ci.ctorId) b
    _  => emitStmt (InstCon ci.ctorSum ci.ctorId FreshCell) (TSum ci.ctorSum) fields b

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
isServiceSym SymPhysicalLink  = True
isServiceSym SymPhysicalInput = True
isServiceSym SymPhysicalReply = True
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

-- Shared IO ABI checker parameterized over head opening (`Just . stripWrap`
-- for concrete TTC-stored signatures in `Builder`, `normaliseHead` in `Call`).
public export
ioTyOkWith : Monad m => (ClosedTerm -> m ClosedTerm) -> PrimType -> Ty -> ClosedTerm -> m Bool
ioTyOkWith openTm word expected raw = do
  tm <- openTm raw
  pure $ case tm of
    PrimVal _ (PrT pt) =>
      if expected == ti64 then pt == word
      else expected /= TUnit && primTypeToTy pt == expected
    t => case unwindApp t of
      (Ref _ (TyCon _) n, []) =>
        let cls = classifyTyConName n in
        (expected == TBuffer && cls == Just STBuffer) || (expected == TUnit && cls == Just STUnit)
      _ => False

public export
ioResultWith : Monad m => (ClosedTerm -> m ClosedTerm) -> PrimType -> List Ty -> ClosedTerm -> m (Maybe ClosedTerm)
ioResultWith openTm word (t :: ts) raw = do
  Bind _ _ (Pi _ rig Explicit dom) cod <- openTm raw | _ => pure Nothing
  let Just rest = shrink cod (Drop Refl) | _ => pure Nothing
  okT <- ioTyOkWith openTm word t dom
  if rig == top && okT then ioResultWith openTm word ts rest else pure Nothing
ioResultWith openTm word [] raw = do
  Bind _ _ (Pi _ rig Explicit dom) cod <- openTm raw | _ => pure Nothing
  let Just rest = shrink cod (Drop Refl) | _ => pure Nothing
  if not (isLinear rig) then pure Nothing else do
    PrimVal _ (PrT WorldType) <- openTm dom | _ => pure Nothing
    restTm <- openTm rest
    let (Ref _ (TyCon _) io, [inner]) = unwindApp restTm | _ => pure Nothing
    pure (if classifyTyConName io == Just STIORes then Just inner else Nothing)

public export
ioAbiOkWith : Monad m => (ClosedTerm -> m ClosedTerm) -> PrimType -> List Ty -> Ty -> ClosedTerm -> m Bool
ioAbiOkWith openTm word tys ret raw = do
  Just inner <- ioResultWith openTm word tys raw | Nothing => pure False
  ioTyOkWith openTm word ret inner

ioAbiOk : PrimType -> List Ty -> Ty -> ClosedTerm -> Bool
ioAbiOk word tys ret raw = ioAbiOkWith (Just . stripWrap) word tys ret raw == Just True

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
  , MkServiceSpec ["Concurrent", "Shard"] "prim__physicalLink" SymPhysicalLink Refl
  , MkServiceSpec ["Concurrent", "Shard"] "prim__physicalInput" SymPhysicalInput Refl
  , MkServiceSpec ["Concurrent", "Shard"] "prim__physicalReply" SymPhysicalReply Refl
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

||| Selector for mutable array updates (replaces function field in `HookOp`).
public export
data ArrayMutKind = MutWrite | MutExchange

public export
Eq ArrayMutKind where
  MutWrite == MutWrite = True
  MutExchange == MutExchange = True
  _ == _ = False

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
  | OpArrayMut ArrayMutKind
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

eqBufScalar : BufScalarKind -> BufScalarKind -> Bool
eqBufScalar BSByte BSByte = True
eqBufScalar BSIntNative BSIntNative = True
eqBufScalar BSDouble BSDouble = True
eqBufScalar (BSBits x) (BSBits y) = x == y
eqBufScalar (BSInt x) (BSInt y) = x == y
eqBufScalar _ _ = False

eqCtorKey : CtorInfo -> CtorInfo -> Bool
eqCtorKey a b = a.ctorSum == b.ctorSum && a.ctorId == b.ctorId && a.ctorName == b.ctorName

public export
Eq HookOp where
  OpBuiltin a == OpBuiltin b = a == b
  OpConst a == OpConst b = a == b
  OpDirEntryError == OpDirEntryError = True
  OpGetChar == OpGetChar = True
  OpExit == OpExit = True
  OpOsClockValid == OpOsClockValid = True
  OpOsClockPart a == OpOsClockPart b = a == b
  OpNewArray a == OpNewArray b = a == b
  OpArrayRead == OpArrayRead = True
  OpArrayMut a == OpArrayMut b = a == b
  OpArraySwap == OpArraySwap = True
  OpNewIORef a == OpNewIORef b = a == b
  OpReadIORef == OpReadIORef = True
  OpWriteIORef == OpWriteIORef = True
  OpIsNullHandle == OpIsNullHandle = True
  OpIdentity == OpIdentity = True
  OpExtent == OpExtent = True
  OpBufNew == OpBufNew = True
  OpBufGet a == OpBufGet b = eqBufScalar a b
  OpBufSet a == OpBufSet b = eqBufScalar a b
  OpBufCopy == OpBufCopy = True
  OpBufSetString == OpBufSetString = True
  OpBufGetString == OpBufGetString = True
  OpBufFileIO a == OpBufFileIO b = a == b
  OpNatCmpZero a == OpNatCmpZero b = a == b
  OpNatMinus == OpNatMinus = True
  OpNatCmp a1 a2 a3 == OpNatCmp b1 b2 b3 = eqCtorKey a1 b1 && eqCtorKey a2 b2 && eqCtorKey a3 b3
  OpNatDivMod a == OpNatDivMod b = a == b
  _ == _ = False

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
  (OpArrayMut MutWrite, [arr, idx, val]) => emitArrayAccess loc arr idx (WriteSlot val) b
  (OpArrayMut MutExchange, [arr, idx, val]) => emitArrayAccess loc arr idx (ExchangeSlot val) b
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
hexByte b = pack [hexDigit (divNatNZ b 16 ItIsSucc), hexDigit (modNatNZ b 16 ItIsSucc)]

hexCodePoint : Nat -> String
hexCodePoint n =
  if n < 0x80 then hexByte n
  else if n < 0x800 then
    hexByte (0xC0 + divNatNZ n 64 ItIsSucc) ++ hexByte (0x80 + modNatNZ n 64 ItIsSucc)
  else if n < 0x10000 then
    hexByte (0xE0 + divNatNZ n 4096 ItIsSucc)
      ++ hexByte (0x80 + modNatNZ (divNatNZ n 64 ItIsSucc) 64 ItIsSucc)
      ++ hexByte (0x80 + modNatNZ n 64 ItIsSucc)
  else
    hexByte (0xF0 + divNatNZ n 262144 ItIsSucc)
      ++ hexByte (0x80 + modNatNZ (divNatNZ n 4096 ItIsSucc) 64 ItIsSucc)
      ++ hexByte (0x80 + modNatNZ (divNatNZ n 64 ItIsSucc) 64 ItIsSucc)
      ++ hexByte (0x80 + modNatNZ n 64 ItIsSucc)

mangleIdentChar : Char -> String
mangleIdentChar '_' = "__"
mangleIdentChar c =
  let code = cast {to = Nat} (ord c) in
  if (code >= 48 && code <= 57) || (code >= 65 && code <= 90) || (code >= 97 && code <= 122)
    then pack [c]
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

||| Unwrap `let`/`plet` chains around an elaborator-inserted `Delay` (`ByElaborator`).
||| Explicit source `Delay` (`InSource`) keeps outer `let` bindings eager.
public export
unwrapDelayedLet : Term vars -> Maybe (Term vars)
unwrapDelayedLet (TDelay _ (MkDelaying _ ByElaborator) _ a) = Just a
unwrapDelayedLet (Bind bfc x b@(Let {}) sc)  = Bind bfc x b <$> unwrapDelayedLet sc
unwrapDelayedLet (Bind bfc x b@(PLet {}) sc) = Bind bfc x b <$> unwrapDelayedLet sc
unwrapDelayedLet _                           = Nothing

public export
data CrossedOut : (m : CallDest) -> (0 p : CallOut m -> Type) -> (0 out : CallOut m) -> Type where
  MkCrossedOut : {0 inner : CallOut m} -> (0 innerOk : p inner) ->
                 (0 kept : ExitPreserved m out inner) -> CrossedOut m p out

||| Lower a checked carrier-crossing application directly using a single
||| unified ordinary/tail path — zero detached shadow tree.
export
lowerCrossing : {auto c : Ref Ctxt Defs} -> (m : CallDest) ->
                {0 p : FnBuilder -> CallOut m -> Type} ->
                (args : List (Term vs)) -> (law : Crossing w gd args) ->
                (owner : Maybe Name) -> (fc : FC) -> (env : LocalEnv vs) -> (tgtTy : Ty) ->
                (b : FnBuilder) ->
                ((b1 : FnBuilder) -> Core (Either FrontErr (Subset (CallOut m) (\r => p b1 r)))) ->
                Core (Either FrontErr (Subset (CallOut m) (\out => CrossedOut m (p (reserve b)) out)))
lowerCrossing m args law owner fc env tgtTy b lower = do
  key <- application owner fc (symbols law) env args
  Right (Element result innerOk) <- lower (reserve b)
    | Left err => pure (Left err)
  pure $ map (\(Element out kept) => Element out (MkCrossedOut innerOk kept))
             (discharge m args law fc env tgtTy b key result)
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

-- Pure, total constructor-specialization helpers (`ctorErasedMask`,
-- `appliedFamily`, `rigidConflict`, `instCtorEqWitnesses`) live in
-- `Front.Lower.Unify`.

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
finStorage : Ty -> Bool
finStorage TUnit             = True
finStorage (TFin b)          = isValidFinBound b
finStorage (TInt _ Unsigned) = True
finStorage TBig              = True
finStorage _                 = False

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
tyConHead : ClosedTerm -> Maybe (Name, List ClosedTerm)
tyConHead tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, args) => Just (tn, args)
  _ => Nothing

public export
ioHead : ClosedTerm -> Maybe ClosedTerm
ioHead tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, [inner]) => if classifyTyConName tn == Just STIO then Just inner else Nothing
  _ => Nothing

public export
isNonErasedBound : IntMap ClosedTerm -> Nat -> Bool
isNonErasedBound bMap pos = case IntMap.lookup (cast pos) bMap of
  Just (Erased _ _) => False
  Just _            => True
  Nothing           => False

distinctNames : NameMap () -> List Name -> Bool
distinctNames seen [] = True
distinctNames seen (n :: ns) = case NameMap.lookup n seen of
  Just _ => False
  Nothing => distinctNames (NameMap.insert n () seen) ns

public export
data PolySiteState
  = SiteUnbuilt FnInfo
  | SiteBuiltAt Nat FnInfo
  | SiteSealed FnInfo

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

||| Resolve a data constructor to its certified `CertifiedSequence` and role when
||| its owning family lowers to `List`. Refuses malformed contracted families.
public export
data CtorProjection : (0 source : Name) -> Type where
  Project : {0 w : CheckedWorld} -> {0 fam : DeclHandle w} -> {0 source : Name} ->
            (0 rep : CertifiedSequence w fam) -> Name -> Nat -> List Bool -> CtorProjection source

public export total
projTag : CtorProjection src -> Nat
projTag (Project _ _ tag _) = tag

public export
data PlacedCtor : (0 info : SumInfo) -> (0 src : Name) -> (0 ci : CtorInfo) -> Type where
  PlacedDirect    : (0 inSum : Elem ci info.ctors) ->
                    (0 sameSum : ci.ctorSum = info.sumId) ->
                    (0 sameName : (ci.ctorName == src) = True) ->
                    PlacedCtor info src ci
  PlacedProjected : (0 proj : CtorProjection src) ->
                    (0 inSum : Elem ci info.ctors) ->
                    (0 sameSum : ci.ctorSum = info.sumId) ->
                    (0 sameTag : ci.ctorId = projTag proj) ->
                    PlacedCtor info src ci

total
getAtElem : (n : Nat) -> (xs : List a) -> Maybe (x : a ** Elem x xs)
getAtElem _     []        = Nothing
getAtElem Z     (x :: _)  = Just (x ** Here)
getAtElem (S k) (_ :: xs) = map (\(y ** el) => (y ** There el)) (getAtElem k xs)

||| A certified source must fit exactly the tag and payload of the selected sum.
export total
placeCtorProof : (info : SumInfo) -> (src : Name) -> Maybe (CtorProjection src) ->
                 Maybe (Subset (CtorInfo, Name, List Bool) (\r => PlacedCtor info src (Builtin.fst r)))
placeCtorProof info src Nothing = do
  (ci ** (inSum, sameName)) <- findElem (\c => c.ctorName == src) info.ctors
  case decEq ci.ctorSum info.sumId of
    Yes sameSum => Just (Element (ci, src, ci.erasedPos) (PlacedDirect inSum sameSum sameName))
    No _ => Nothing
placeCtorProof info src (Just proj@(Project _ name tag mask)) = do
  guard (isExactListName info.tyName)
  (ci ** inSum) <- getAtElem tag info.ctors
  let layout = if tag == 0 then [True] else [True, False, False]
  guard (ci.ctorName == name && ci.erasedPos == layout &&
         ci.arity == length layout && S (length ci.fieldTys) == ci.arity)
  case (decEq ci.ctorSum info.sumId, decEq ci.ctorId (projTag proj)) of
    (Yes sameSum, Yes sameId) => Just (Element (ci, src, mask) (PlacedProjected proj inSum sameSum sameId))
    _ => Nothing

||| Single authoritative sum-layout registry indexed by `CheckedWorld`.
||| Constructor `MkSumRegistry` is private: every nominal, union, and poly sum
||| ID and every `CtorInfo` is allocated and sealed exclusively here.
export
record SumRegistry (0 w : CheckedWorld) where
  constructor MkSumRegistry
  srNext     : Nat
  srNominal  : SortedMap (DeclHandle w, List (List KeyNode)) Nat
  srUnion    : SortedMap UnionKey Nat
  srPoly     : SortedMap (List KeyNode) Nat
  srEntries  : IntMap SumInfo
  srPending  : IntMap ()
  srOpenPoly : IntMap ()

export
emptySumRegistry : SumRegistry w
emptySumRegistry = MkSumRegistry 0 SortedMap.empty SortedMap.empty SortedMap.empty IntMap.empty IntMap.empty IntMap.empty

export
registryNextSum : SumRegistry w -> Nat
registryNextSum = (.srNext)

export
lookupSumInfoReg : Nat -> SumRegistry w -> Maybe SumInfo
lookupSumInfoReg sid reg = IntMap.lookup (cast sid) reg.srEntries

export
sumInfosMap : SumRegistry w -> IntMap SumInfo
sumInfosMap reg = reg.srEntries

export
lookupSumCtors : Nat -> SumRegistry w -> Maybe (List CtorInfo)
lookupSumCtors sid reg = (.ctors) <$> IntMap.lookup (cast sid) reg.srEntries

public export total
hasCtorLeaf : Name -> String -> Bool
hasCtorLeaf n leaf = maybe False (\p => (snd p).text == leaf) (splitLeaf n)

export
requireNamedCtorReg : Loc -> SumRegistry w -> (sid : Nat) -> (expectedLeaf : String) -> (cid : Nat) -> Either FrontErr CtorInfo
requireNamedCtorReg loc reg sid expectedLeaf cid =
  case lookupSumCtors sid reg >>= Data.List.find (\ci => ci.ctorId == cid && not ci.isImpossible && hasCtorLeaf ci.ctorName expectedLeaf) of
    Just ci => Right ci
    Nothing => Left (refuseAt RefType loc ("missing constructor " ++ expectedLeaf ++ " (#" ++ show cid ++ ") of sum#" ++ show sid)
                       "check the generated constructor layout")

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

export
coerceFinDirect : (loc : Loc) -> (u : UOpId) -> (actTy, expTy : Ty) ->
                  (plan : DirectFin) -> (b0 : FnBuilder) ->
                  Either FrontErr (UOpId, FnBuilder)
coerceFinDirect _   u _     _     FCKeep             b0 = Right (u, b0)
coerceFinDirect _   _ _     _     (FCUnitZeroLit cv) b0 = Right (emitConst cv b0)
coerceFinDirect loc u actTy expTy (FCFinBounded bnd) b0 = do
  fv <- emitFinUnwrap loc u actTy b0
  (b2 ** prf) <- emitBelow loc fv.fvRaw fv.fvBound fv.fvBuilder fv.fvProof bnd
  if expTy == TBig
    then emitCast loc CastNumWiden TBig fv.fvRaw b2
    else emitFinWrapChecked loc fv.fvRaw (min fv.fvBound bnd) b2 prf expTy

-- A reservation belongs to one declaration and instantiation of this world.
isPendingAt : SumRegistry w -> Nat -> DeclHandle w -> List ClosedTerm -> Bool
isPendingAt reg sid owner keyArgs =
  isJust (IntMap.lookup (cast sid) reg.srPending) &&
  SortedMap.lookup (owner, map termKey keyArgs) reg.srNominal == Just sid

export
isPolySumIn : SumRegistry w -> Nat -> Bool
isPolySumIn reg sid = case IntMap.lookup (cast sid) reg.srEntries of
  Just (MkSumInfo _ _ _ (Functions _)) => True
  _ => False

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

||| Reserve (or reuse) a nominal sum ID in `SumRegistry w`. Caller NEVER picks `sid`.
export
reserveNominalSum : {0 w : CheckedWorld} -> {0 gd : GlobalDef} ->
                    (reg : SumRegistry w) -> (decl : Declaration w gd) ->
                    (keyArgs : List ClosedTerm) ->
                    Maybe (Either Nat (Nat, SumRegistry w))
reserveNominalSum reg decl keyArgs = case (declarationDef decl).definition of
  TCon ar _ _ fl _ (Just dcons) _ =>
    if fl.external || length keyArgs /= ar then Nothing
    else
      let tyName = declarationName decl
          key = (declarationHandle decl, map termKey keyArgs) in
      case SortedMap.lookup key reg.srNominal of
        Just existing => Just (Left existing)
        Nothing => do
          guard (distinctNames NameMap.empty dcons)
          let sid = reg.srNext
              entry = MkSumInfo sid tyName [] (Nominal keyArgs)
              reg' = { srNext    := S sid
                     , srNominal $= SortedMap.insert key sid
                     , srEntries $= IntMap.insert (cast sid) entry
                     , srPending $= IntMap.insert (cast sid) () } reg
          pure (Right (sid, reg'))
  _ => Nothing

buildNominalCtors : (sid : Nat) -> (nextTag : Nat) -> (dcons : List Name) ->
                    All (\_ => (Nat, Maybe (List Bool, List Ty))) dcons -> List CtorInfo
buildNominalCtors _ _ [] [] = []
buildNominalCtors sid nextTag (dc :: dcs) ((car, Just (erasedPos, fts)) :: rest) =
  MkCtorInfo sid dc nextTag car erasedPos fts False :: buildNominalCtors sid (S nextTag) dcs rest
buildNominalCtors sid nextTag (dc :: dcs) ((car, Nothing) :: rest) =
  MkCtorInfo sid dc nextTag car [] [] True :: buildNominalCtors sid (S nextTag) dcs rest

||| Finalize a reserved nominal sum by deriving sequential tags `0, 1, ...`
||| inside `Builder` and sealing the layout into `SumRegistry w`.
export
finalizeNominalSum : {0 w : CheckedWorld} -> {0 gd : GlobalDef} ->
                     (reg : SumRegistry w) -> (sid : Nat) ->
                     (decl : Declaration w gd) -> (keyArgs : List ClosedTerm) ->
                     (dconList : List Name) ->
                     (specs : All (\_ => (Nat, Maybe (List Bool, List Ty))) dconList) ->
                     Maybe (SumRegistry w, List CtorInfo)
finalizeNominalSum reg sid decl keyArgs dconList specs =
  let tyName = declarationName decl in
  case (declarationDef decl).definition of
    TCon _ _ _ _ _ (Just dcons) _ =>
      if isPendingAt reg sid (declarationHandle decl) keyArgs && dconList == dcons then
        let cInfos = buildNominalCtors sid 0 dconList specs
            entry = MkSumInfo sid tyName cInfos (Nominal keyArgs)
            reg' = { srEntries $= IntMap.insert (cast sid) entry
                   , srPending $= IntMap.delete (cast sid) } reg
        in Just (reg', cInfos)
      else Nothing
    _ => Nothing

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
          arms = maybe [] numbers (IntMap.lookup (cast sid) reg.srEntries)
      in (sid, ctors, arms, reg)
    Nothing =>
      let sid = reg.srNext
          mkC : Nat -> Ty -> CtorInfo
          mkC cid t = if t == TUnit then MkCtorInfo sid tyName cid 0 [] [] False
                      else MkCtorInfo sid tyName cid 1 [False] [t] False
          cInfos = zipWith mkC [0 .. length uniq] uniq
          arms = mapMaybe (\(t, ci) => toMaybe (elem t numeric) ci) (zip uniq cInfos)
          entry = MkSumInfo sid tyName cInfos (Union arms)
          reg' = { srNext    := S sid
                 , srUnion   $= SortedMap.insert key sid
                 , srEntries $= IntMap.insert (cast sid) entry } reg
      in (sid, cInfos, arms, reg')

||| Allocate (or reuse) a polymorphic function sum in `SumRegistry w`.
export
registerPolySum : SumRegistry w -> (masked : ClosedTerm) -> (mkName : Nat -> Name) ->
                  (Either Nat (Nat, Name, SumRegistry w))
registerPolySum reg masked mkName =
  let key = map layoutNode (termKey masked) in
  case SortedMap.lookup key reg.srPoly of
    Just sid => Left sid
    Nothing =>
      let sid = reg.srNext
          nm = mkName sid
          entry = MkSumInfo sid nm [] (Functions masked)
          reg' = { srNext     := S sid
                 , srPoly     $= SortedMap.insert key sid
                 , srEntries  $= IntMap.insert (cast sid) entry
                 , srOpenPoly $= IntMap.insert (cast sid) () } reg
      in Right (sid, nm, reg')
  where
    -- The field declaration and its generated projection receive fresh
    -- universe names. Keep the checked telescope in Functions, but index
    -- their shared runtime family by the sort at each position.
    layoutNode : KeyNode -> KeyNode
    layoutNode (Level _) = Form "Type"
    layoutNode k = k

||| Append one sequential closure-capture constructor to an open polymorphic
||| sum inside `SumRegistry w` (no external `MkCtorInfo` construction).
export
addPolyMemberCtor : SumRegistry w -> (sid : Nat) -> (ctorName : Name) -> (capTys : List Ty) ->
                    Maybe (CtorInfo, List CtorInfo, SumRegistry w)
addPolyMemberCtor reg sid ctorName capTys =
  if not (isJust (IntMap.lookup (cast sid) reg.srOpenPoly)) then Nothing
  else case IntMap.lookup (cast sid) reg.srEntries of
    Just (MkSumInfo esid nm ctors (Functions masked)) =>
      let cid = length ctors
          newCtor = MkCtorInfo esid ctorName cid (length capTys) (replicate (length capTys) False) capTys False
          ctors' = ctors ++ [newCtor]
          entry' = MkSumInfo esid nm ctors' (Functions masked)
          reg' = { srEntries $= IntMap.insert (cast esid) entry' } reg
      in Just (newCtor, ctors', reg')
    _ => Nothing

||| Seal an open polymorphic sum once all polymorphic dispatch sites are built.
export
sealPolySum : SumRegistry w -> (sid : Nat) -> Maybe (SumRegistry w)
sealPolySum reg sid =
  if isJust (IntMap.lookup (cast sid) reg.srOpenPoly) then
    Just ({ srOpenPoly $= IntMap.delete (cast sid) } reg)
  else if isPolySumIn reg sid then Just reg
  else Nothing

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

||| Sealed certificate issued exclusively by `buildSumTransport`.
export
data SumTransportCert : (0 w : CheckedWorld) -> (0 b : BuiltBody) -> Type where
  MkSumTransportCert : SumTransportCert w b

public export
data TransportArmPlan : (0 w : CheckedWorld) -> (0 originTy, targetForm : ClosedTerm) ->
                        (0 sCtor : CtorInfo) -> (0 dstCtors : List CtorInfo) -> Type where
  ArmBlocked : (0 reason : TransportBlock w originTy targetForm sCtor dstCtors) ->
               TransportArmPlan w originTy targetForm sCtor dstCtors
  ArmFields  : List (UOpId -> FnBuilder -> Core (Either FrontErr (UOpId, FnBuilder))) ->
               TransportArmPlan w originTy targetForm sCtor dstCtors

-- Non-source helpers are determined by a recipe or a complete transport.
export
data SupportBody : (0 w : CheckedWorld) -> (0 b : BuiltBody) -> Type where
  DerivedSynth        : {0 w : CheckedWorld} -> {0 b : BuiltBody} -> {0 endpoint : RegionEnd} ->
                        (0 recipe : SynthRecipe) ->
                        (0 built : buildSynthRecipe recipe (bodyInfo b) = Right endpoint) ->
                        (0 sealed : finishRoot endpoint = Right b) ->
                        SupportBody w b
  DerivedSumTransport : {0 w : CheckedWorld} -> {0 b : BuiltBody} ->
                        (0 cert : SumTransportCert w b) ->
                        SupportBody w b

||| Sole sealed emitter and certifier for synthesized helper recipes.
export
buildVerifiedRecipe : {0 w : CheckedWorld} -> (info : FnInfo) -> (recipe : SynthRecipe) ->
                      Either FrontErr (Subset BuiltBody (\g => SupportBody w g))
buildVerifiedRecipe info recipe = do
  Element end built <- checkE (buildSynthRecipe recipe info)
  Element body sealed <- mapFst (ErrInternal (builderFnName (snd end)) . Misbuilt . show) (finishRootProof end)
  case decEqFnInfo (bodyInfo body) info of
    No _ => Left (ErrInternal info.mangledName Misfit)
    Yes infoEq => Right (Element body
      (DerivedSynth recipe
        (replace {p = \i => buildSynthRecipe recipe i = Right end} (sym infoEq) built)
        sealed))

||| Sole sealed emitter and certifier for sum-transport helper functions.
export
buildSumTransport : {0 w : CheckedWorld} -> {0 originTy, targetForm : ClosedTerm} ->
                    (loc : Loc) -> (fnI : FnInfo) ->
                    (srcInfo, dstInfo : SumInfo) ->
                    ((sCtor, dCtor : CtorInfo) ->
                     (0 inDst : Elem dCtor dstInfo.ctors) ->
                     (0 sameName : (dCtor.ctorName == sCtor.ctorName) = True) ->
                     Core (Either FrontErr (TransportArmPlan w originTy targetForm sCtor dstInfo.ctors))) ->
                    Core (Either FrontErr (body : BuiltBody ** SupportBody w body))
buildSumTransport loc fnI srcInfo dstInfo planArm =
  case (decEqParamList fnI.paramTys [(TSum srcInfo.sumId, Owned)],
        decEqTy fnI.retTy (TSum dstInfo.sumId)) of
    (Yes _, Yes _) => case initFnBuilder fnI of
      ([srcP], b0) => case emitTag loc srcP b0 of
        Left err => pure (Left err)
        Right (tagU, b1) => do
          Right (arms, b2) <- buildArms srcP srcInfo.ctors b1
            | Left err => pure (Left err)
          case finishSubRegion (CrashAt CrashPremiseFalse loc, enterArm b2) of
            Left err => pure (Left (ErrInternal (builderFnName b2) (Misbuilt (show err))))
            Right (defR, b3) => case finishRoot (BranchOn tagU arms defR, b3) of
              Left err => pure (Left (ErrInternal (builderFnName b3) (Misbuilt (show err))))
              Right body => case (decEqFnInfo (bodyInfo body) fnI,
                                  decEqParamList (bodyInfo body).paramTys [(TSum srcInfo.sumId, Owned)],
                                  decEqTy (bodyInfo body).retTy (TSum dstInfo.sumId)) of
                (Yes _, Yes _, Yes _) => pure (Right (body ** DerivedSumTransport MkSumTransportCert))
                _ => pure (Left (ErrInternal fnI.mangledName Misfit))
      _ => pure (Left (ErrInternal fnI.mangledName Misfit))
    _ => pure (Left (ErrInternal fnI.mangledName Misfit))
  where
    closeDead : FnBuilder -> Core (Either FrontErr (RegionId, FnBuilder))
    closeDead b = pure $ case finishSubRegion (CrashAt CrashPremiseFalse loc, enterArm b) of
      Left err => Left (ErrInternal (builderFnName b) (Misbuilt (show err)))
      Right ok => Right ok

    buildFields : UOpId -> CtorInfo -> Nat -> List Ty ->
                  List (UOpId -> FnBuilder -> Core (Either FrontErr (UOpId, FnBuilder))) ->
                  FnBuilder -> Core (Either FrontErr (List UOpId, FnBuilder))
    buildFields _ _ _ [] [] b = pure (Right ([], b))
    buildFields srcP sCtor i (dTy :: dTys) (coerce :: cs) b = do
      Right (fU, b1) <- pure (emitField loc sCtor i srcP b) | Left err => pure (Left err)
      Right (fU', b2) <- coerce fU b1 | Left err => pure (Left err)
      True <- pure (tyOfNode b2 fU' == Just dTy && builderFn b2 == builderFn b1)
        | False => pure (Left (refuseAt RefType loc "transported field failed type or function identity check"
                                 "report this internal sum transport mismatch"))
      Right (fs, b3) <- buildFields srcP sCtor (S i) dTys cs b2 | Left err => pure (Left err)
      pure (Right (fU' :: fs, b3))
    buildFields _ _ _ _ _ _ =
      pure (Left (refuseAt RefType loc "destination constructor mismatched during sum transport"
                    "report this internal sum transport mismatch"))

    buildArm : UOpId -> CtorInfo -> FnBuilder -> Core (Either FrontErr (RegionId, FnBuilder))
    buildArm srcP sCtor b =
      if sCtor.ctorSum /= srcInfo.sumId then
        pure (Left (refuseAt RefType loc "source constructor sum mismatch during transport"
                      "report this internal sum transport mismatch"))
      else if sCtor.isImpossible then closeDead b
      else case findElem (\dc => dc.ctorName == sCtor.ctorName && not dc.isImpossible && length dc.fieldTys == length sCtor.fieldTys) dstInfo.ctors of
        Nothing => if noLiveTransportDst sCtor dstInfo.ctors
                     then closeDead b
                     else pure (Left (ErrInternal (show sCtor.ctorName) Misfit))
        Just (dCtor ** (inDst, _)) => do
          Just sameName <- pure (checkTrue (dCtor.ctorName == sCtor.ctorName))
            | Nothing => pure (Left (ErrInternal (show sCtor.ctorName) Misfit))
          Right plan <- planArm sCtor dCtor inDst sameName | Left err => pure (Left err)
          case plan of
            ArmBlocked _ => closeDead b
            ArmFields coercers =>
              if dCtor.ctorSum /= dstInfo.sumId || dCtor.isImpossible || length dCtor.fieldTys /= length sCtor.fieldTys then
                pure (Left (refuseAt RefType loc "destination constructor mismatched during sum transport"
                              "report this internal sum transport mismatch"))
              else do
                Right (fUids, bF) <- buildFields srcP sCtor 0 dCtor.fieldTys coercers (enterArm b)
                  | Left err => pure (Left err)
                Right (u, bC) <- pure (emitCon loc dCtor fUids bF) | Left err => pure (Left err)
                pure $ case finishSubRegion (YieldValue u, bC) of
                  Left err => Left (ErrInternal (builderFnName bC) (Misbuilt (show err)))
                  Right ok => Right ok

    buildArms : UOpId -> List CtorInfo -> FnBuilder -> Core (Either FrontErr (List (Integer, RegionId), FnBuilder))
    buildArms _ [] b = pure (Right ([], b))
    buildArms srcP (sc :: rest) b = do
      Right (rgnId, b1) <- buildArm srcP sc b | Left err => pure (Left err)
      Right (more, b2) <- buildArms srcP rest b1 | Left err => pure (Left err)
      pure (Right ((cast sc.ctorId, rgnId) :: more, b2))
