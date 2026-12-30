-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Reasons for refusing malformed graphs, ownership claims or image entry points.
module UOp.Arena.Error

import Data.List
import Data.Maybe
import public UOp.Arena.Graph
import UOp.ExtSym
import UOp.Op
import UOp.Types

%default total

public export
data ClosureErrorKind
  = ClosUndeclaredLambda
  | ClosUndeclaredApply
  | ClosApplyMismatch

public export
Eq ClosureErrorKind where
  ClosUndeclaredLambda == ClosUndeclaredLambda = True
  ClosUndeclaredApply  == ClosUndeclaredApply  = True
  ClosApplyMismatch    == ClosApplyMismatch    = True
  _                    == _                    = False

public export
Show ClosureErrorKind where
  show ClosUndeclaredLambda = "undeclared lambda"
  show ClosUndeclaredApply  = "undeclared application"
  show ClosApplyMismatch    = "application differs from declaration"

public export
data TypeCheckReason
  = TCRMultipleBodyOwners RegionId
  | TCRInvalidArrayBuild
  | TCRInvalidArrayUpdate
  | TCRSwitchKeyOutOfRange Integer Ty
  | TCRCallSigMismatch CallTarget
  | TCRUnknownCallee FnId
  | TCRUnscheduledBodyOwner
  | TCRUnprovedVariant Ty Integer UOpId
  | TCRUnprovedNonZero UOpId UOpId
  | TCRUnprovedFinite UOpId UOpId
  | TCRUnprovedFinBound UOpId Integer UOpId
  | TCRWrongScheduledRegion RegionId
  | TCRUnprovedRustPrefix UOpId UOpId
  | TCRMissingRustBufferLen
  | TCRNonNullaryAtom Ty Integer
  | TCRStaticConDynamicInput UOpId
  | TCRUnknownCtor Ty Integer
  | TCRHoleMaskOverflow Ty Integer
  | TCRConFieldMismatch Ty Integer (List Ty) (List Ty)
  | TCRInvalidTag (List Ty)
  | TCRInvalidApplyTarget (List Ty)
  | TCRSharedMemoHasCaptures
  | TCRInvalidCafInit
  | TCRDupStrictlyLinear Ty
  | TCRReuseMaskOverflow Ty Integer
  | TCRExternal ExtSymError
  | TCRReturnMismatch Ty Ty
  | TCRArrayViewEscapes
  | TCRUnownedRegion RegionKind RegionId
  | TCRRegionArgMismatch RegionId
  | TCRInvalidOp Op (List Ty) Ty
  | TCRMalformed Op

public export
Eq TypeCheckReason where
  TCRMultipleBodyOwners a == TCRMultipleBodyOwners b = a == b
  TCRInvalidArrayBuild == TCRInvalidArrayBuild = True
  TCRInvalidArrayUpdate == TCRInvalidArrayUpdate = True
  TCRSwitchKeyOutOfRange k1 t1 == TCRSwitchKeyOutOfRange k2 t2 = k1 == k2 && t1 == t2
  TCRCallSigMismatch t1 == TCRCallSigMismatch t2 = t1 == t2
  TCRUnknownCallee a == TCRUnknownCallee b = a == b
  TCRUnscheduledBodyOwner == TCRUnscheduledBodyOwner = True
  TCRUnprovedVariant t1 c1 u1 == TCRUnprovedVariant t2 c2 u2 = t1 == t2 && c1 == c2 && u1 == u2
  TCRUnprovedNonZero d1 u1 == TCRUnprovedNonZero d2 u2 = d1 == d2 && u1 == u2
  TCRUnprovedFinite v1 u1 == TCRUnprovedFinite v2 u2 = v1 == v2 && u1 == u2
  TCRUnprovedFinBound v1 b1 u1 == TCRUnprovedFinBound v2 b2 u2 = v1 == v2 && b1 == b2 && u1 == u2
  TCRWrongScheduledRegion a == TCRWrongScheduledRegion b = a == b
  TCRUnprovedRustPrefix n1 b1 == TCRUnprovedRustPrefix n2 b2 = n1 == n2 && b1 == b2
  TCRMissingRustBufferLen == TCRMissingRustBufferLen = True
  TCRNonNullaryAtom t1 c1 == TCRNonNullaryAtom t2 c2 = t1 == t2 && c1 == c2
  TCRStaticConDynamicInput a == TCRStaticConDynamicInput b = a == b
  TCRUnknownCtor t1 c1 == TCRUnknownCtor t2 c2 = t1 == t2 && c1 == c2
  TCRHoleMaskOverflow t1 c1 == TCRHoleMaskOverflow t2 c2 = t1 == t2 && c1 == c2
  TCRConFieldMismatch t1 c1 e1 g1 == TCRConFieldMismatch t2 c2 e2 g2 = t1 == t2 && c1 == c2 && e1 == e2 && g1 == g2
  TCRInvalidTag a == TCRInvalidTag b = a == b
  TCRInvalidApplyTarget a == TCRInvalidApplyTarget b = a == b
  TCRSharedMemoHasCaptures == TCRSharedMemoHasCaptures = True
  TCRInvalidCafInit == TCRInvalidCafInit = True
  TCRDupStrictlyLinear a == TCRDupStrictlyLinear b = a == b
  TCRReuseMaskOverflow t1 c1 == TCRReuseMaskOverflow t2 c2 = t1 == t2 && c1 == c2
  TCRExternal a == TCRExternal b = a == b
  TCRReturnMismatch a1 b1 == TCRReturnMismatch a2 b2 = a1 == a2 && b1 == b2
  TCRArrayViewEscapes == TCRArrayViewEscapes = True
  TCRUnownedRegion k1 r1 == TCRUnownedRegion k2 r2 = k1 == k2 && r1 == r2
  TCRRegionArgMismatch a == TCRRegionArgMismatch b = a == b
  TCRInvalidOp o1 ts1 t1 == TCRInvalidOp o2 ts2 t2 = o1 == o2 && ts1 == ts2 && t1 == t2
  TCRMalformed a == TCRMalformed b = a == b
  _ == _ = False

public export
Show TypeCheckReason where
  show (TCRMultipleBodyOwners r) = "region body r" ++ show r ++ " has multiple owners"
  show TCRInvalidArrayBuild = "invalid array_build result or extents"
  show TCRInvalidArrayUpdate = "invalid array_update operands or element"
  show (TCRSwitchKeyOutOfRange k t) = "switch key " ++ show k ++ " outside " ++ show t
  show (TCRCallSigMismatch ct) = show ct.kind ++ " f" ++ show ct.callee ++ " signature mismatch"
  show (TCRUnknownCallee fn) = "unknown callee f" ++ show fn
  show TCRUnscheduledBodyOwner = "indexed body has no scheduled owner"
  show (TCRUnprovedVariant t c v) = "constructor " ++ show t ++ "." ++ show c ++ " not established for projection of v" ++ show v
  show (TCRUnprovedNonZero d u) = "divisor v" ++ show d ++ " not established nonzero at demand v" ++ show u
  show (TCRUnprovedFinite v u) = "unproved finite input v" ++ show v ++ " at demand v" ++ show u
  show (TCRUnprovedFinBound v b u) = "unproved Fin<" ++ show b ++ "> bound on v" ++ show v ++ " at v" ++ show u
  show (TCRWrongScheduledRegion r) = "wrong scheduled region r" ++ show r
  show (TCRUnprovedRustPrefix n b) = "Rust prefix v" ++ show n ++ " not established for buffer v" ++ show b
  show TCRMissingRustBufferLen = "missing Rust buffer length"
  show (TCRNonNullaryAtom t c) = "atom " ++ show t ++ "." ++ show c ++ " requires a nullary constructor"
  show (TCRStaticConDynamicInput u) = "static constructor depends on dynamic v" ++ show u
  show (TCRUnknownCtor t c) = "unknown constructor " ++ show t ++ "." ++ show c
  show (TCRHoleMaskOverflow t c) = "hole mask exceeds arity of " ++ show t ++ "." ++ show c
  show (TCRConFieldMismatch t c exp got) = "constructor " ++ show t ++ "." ++ show c ++ " expects " ++ show exp ++ ", got " ++ show got
  show (TCRInvalidTag ts) = "tag expects sum, got " ++ show ts
  show (TCRInvalidApplyTarget ts) = "apply expects closure, got " ++ show ts
  show TCRSharedMemoHasCaptures = "shared memo cannot have local captures"
  show TCRInvalidCafInit = "caf requires a nullary constant atom initializer"
  show (TCRDupStrictlyLinear t) = "cannot dup strictly linear type " ++ show t
  show (TCRReuseMaskOverflow t c) = "reuse mask exceeds arity of " ++ show t ++ "." ++ show c
  show (TCRExternal e) = show e
  show (TCRReturnMismatch got exp) = "return type " ++ show got ++ " != region result " ++ show exp
  show TCRArrayViewEscapes = "array view escapes its backing"
  show (TCRUnownedRegion k r) = "unowned " ++ rgnKindName k ++ " region r" ++ show r
  show (TCRRegionArgMismatch r) = "region r" ++ show r ++ " argument signature mismatch"
  show (TCRInvalidOp o ts t) = "invalid " ++ opName o ++ " " ++ show ts ++ " -> " ++ show t
  show (TCRMalformed o) = "malformed " ++ show o

public export
data VerifyError
  = ErrInFunction String VerifyError
  | ErrDuplicateFunction FnId
  | ErrDuplicateFnLabel
  | ErrUnissuedFunction FnId
  | ErrMissingEntryFn FnId
  | ErrDuplicateSum Nat
  | ErrOpenType Ty
  | ErrResidualClosures
  | ErrMissingRegion RegionId
  | ErrMissingNode UOpId
  | ErrMissingFunction FnId
  | ErrDuplicateNodeId UOpId
  | ErrDuplicateRegionId RegionId
  | ErrBadRootRegion RegionId
  | ErrCyclicRegionTree RegionId
  | ErrOrphanRegion RegionId
  | ErrPhaseViolation Phase Op UOpId
  | ErrNonTerminatorAsTerm Op UOpId
  | ErrTerminatorInStmts Op UOpId
  | ErrFloatingStmt Op UOpId
  | ErrDuplicateEffectfulStmt UOpId
  | ErrOperandNotDominating UOpId RegionId RegionId
  | ErrUseBeforeDef UOpId UOpId RegionId
  | ErrCyclicPureDag UOpId
  | ErrBadJumpTarget RegionId RegionId
  | ErrJumpArgMismatch RegionId RegionId
  | ErrBadChildRegion RegionId RegionId
  | ErrDuplicateSwitchKey UOpId Integer
  | ErrTypeMismatch UOpId TypeCheckReason
  | ErrClosureSigMismatch UOpId Nat ClosureErrorKind

public export
Eq VerifyError where
  ErrInFunction f a == ErrInFunction g b = f == g && a == b
  ErrDuplicateFunction f == ErrDuplicateFunction g = f == g
  ErrDuplicateFnLabel == ErrDuplicateFnLabel = True
  ErrUnissuedFunction f == ErrUnissuedFunction g = f == g
  ErrMissingEntryFn f == ErrMissingEntryFn g = f == g
  ErrResidualClosures == ErrResidualClosures = True
  ErrOpenType a == ErrOpenType b = a == b
  ErrDuplicateSum a == ErrDuplicateSum b = a == b
  ErrMissingRegion a == ErrMissingRegion b = a == b
  ErrMissingNode a == ErrMissingNode b = a == b
  ErrMissingFunction a == ErrMissingFunction b = a == b
  ErrDuplicateNodeId a == ErrDuplicateNodeId b = a == b
  ErrDuplicateRegionId a == ErrDuplicateRegionId b = a == b
  ErrBadRootRegion a == ErrBadRootRegion b = a == b
  ErrCyclicRegionTree a == ErrCyclicRegionTree b = a == b
  ErrOrphanRegion a == ErrOrphanRegion b = a == b
  ErrPhaseViolation p1 o1 u1 == ErrPhaseViolation p2 o2 u2 = p1 == p2 && o1 == o2 && u1 == u2
  ErrNonTerminatorAsTerm o1 u1 == ErrNonTerminatorAsTerm o2 u2 = o1 == o2 && u1 == u2
  ErrTerminatorInStmts o1 u1 == ErrTerminatorInStmts o2 u2 = o1 == o2 && u1 == u2
  ErrFloatingStmt o1 u1 == ErrFloatingStmt o2 u2 = o1 == o2 && u1 == u2
  ErrDuplicateEffectfulStmt a == ErrDuplicateEffectfulStmt b = a == b
  ErrOperandNotDominating u1 a1 b1 == ErrOperandNotDominating u2 a2 b2 = u1 == u2 && a1 == a2 && b1 == b2
  ErrUseBeforeDef a1 b1 r1 == ErrUseBeforeDef a2 b2 r2 = a1 == a2 && b1 == b2 && r1 == r2
  ErrCyclicPureDag a == ErrCyclicPureDag b = a == b
  ErrBadJumpTarget a1 b1 == ErrBadJumpTarget a2 b2 = a1 == a2 && b1 == b2
  ErrJumpArgMismatch a1 b1 == ErrJumpArgMismatch a2 b2 = a1 == a2 && b1 == b2
  ErrBadChildRegion a1 b1 == ErrBadChildRegion a2 b2 = a1 == a2 && b1 == b2
  ErrDuplicateSwitchKey u1 k1 == ErrDuplicateSwitchKey u2 k2 = u1 == u2 && k1 == k2
  ErrTypeMismatch u1 r1 == ErrTypeMismatch u2 r2 = u1 == u2 && r1 == r2
  ErrClosureSigMismatch u1 c1 k1 == ErrClosureSigMismatch u2 c2 k2 = u1 == u2 && c1 == c2 && k1 == k2
  _ == _ = False

public export
Show VerifyError where
  show (ErrInFunction fn err) = "@" ++ fn ++ ": " ++ show err
  show (ErrDuplicateFunction fn) = "duplicate function f" ++ show fn ++ " in UIRModule"
  show ErrDuplicateFnLabel = "duplicate function label in UIRModule"
  show (ErrUnissuedFunction fn) = "function f" ++ show fn ++ " is not below the next id"
  show (ErrMissingEntryFn fn) = "missing entry function f" ++ show fn
  show ErrResidualClosures = "closure declarations after defunctionalization"
  show (ErrOpenType t) = "undeclared sum or closure in " ++ show t
  show (ErrDuplicateSum sid) = "duplicate sumId #" ++ show sid ++ " in UIRModule"
  show (ErrMissingRegion r) = "missing region r" ++ show r
  show (ErrMissingNode u) = "missing node v" ++ show u
  show (ErrMissingFunction i) = "missing function #" ++ show i
  show (ErrDuplicateNodeId u) = "duplicate node id v" ++ show u
  show (ErrDuplicateRegionId r) = "duplicate region id r" ++ show r
  show (ErrBadRootRegion r) = "invalid root region r" ++ show r
  show (ErrCyclicRegionTree r) = "cyclic region parent tree at r" ++ show r
  show (ErrOrphanRegion r) = "region r" ++ show r ++ " does not reach root"
  show (ErrPhaseViolation _ o u) = "op " ++ show o ++ " forbidden in phase at v" ++ show u
  show (ErrNonTerminatorAsTerm o u) = "non-terminator " ++ show o ++ " as term at v" ++ show u
  show (ErrTerminatorInStmts o u) = "terminator " ++ show o ++ " inside stmts at v" ++ show u
  show (ErrFloatingStmt o u) = "floating non-pure op " ++ show o ++ " outside stmts at v" ++ show u
  show (ErrDuplicateEffectfulStmt u) = "duplicate statement v" ++ show u
  show (ErrOperandNotDominating u defR useR) = "v" ++ show u ++ " in r" ++ show defR ++ " does not dominate r" ++ show useR
  show (ErrUseBeforeDef useU defU r) = "v" ++ show useU ++ " uses later stmt v" ++ show defU ++ " in r" ++ show r
  show (ErrCyclicPureDag u) = "cyclic pure DAG through v" ++ show u
  show (ErrBadJumpTarget fromR toR) = "invalid jump from r" ++ show fromR ++ " to r" ++ show toR
  show (ErrJumpArgMismatch fromR toR) = "jump args mismatch from r" ++ show fromR ++ " to r" ++ show toR
  show (ErrBadChildRegion p c) = "bad child region r" ++ show c ++ " under r" ++ show p
  show (ErrDuplicateSwitchKey u k) = "duplicate switch key " ++ show k ++ " at v" ++ show u
  show (ErrTypeMismatch u why) = "type error at v" ++ show u ++ ": " ++ show why
  show (ErrClosureSigMismatch u cid why) = "closure #" ++ show cid ++ " signature mismatch at v" ++ show u ++ ": " ++ show why

||| A node whose operands, result or payload the verifier would have refused.
||| Only for a fault that no other reason names.
export
malformed : UOpNode -> VerifyError
malformed nd = ErrTypeMismatch nd.nodeId (TCRMalformed nd.op)

public export
data CreditFailure
  = CFUnknownCallee FnId
  | CFUnpackSlotMismatch
  | CFUnpackFieldCount
  | CFReleaseCarriesFields
  | CFResetMissingCell
  | CFReuseTagMismatch
  | CFReuseMaskUnchanged
  | CFUnloweredOp Op
  | CFInvalidExchange
  | CFInvalidStmt Op
  | CFInvalidTerminator
  | CFMissingInstruction
  | CFMissingSuspension
  | CFCallResultNotCapture
  | CFPathDependentCapture UOpId
  | CFMissingDestinationInstr
  | CFInvalidDestinationUse
  | CFMissingDestinationEntry
  | CFInvalidDestinationEntry
  | CFUnpairedDestinationLoad
  | CFDestinationEscapesScope
  | CFIncompleteDestinationTransfer
  | CFDestinationsNeedLinkedCheck
  | CFMissingSuspensionSource
  | CFFrameSlotCountChanged
  | CFBrokenFrameDestination
  | CFInvalidFrameRoute
  | CFUnmatchedFrameOp

public export
Eq CreditFailure where
  CFUnknownCallee a == CFUnknownCallee b = a == b
  CFUnpackSlotMismatch == CFUnpackSlotMismatch = True
  CFUnpackFieldCount == CFUnpackFieldCount = True
  CFReleaseCarriesFields == CFReleaseCarriesFields = True
  CFResetMissingCell == CFResetMissingCell = True
  CFReuseTagMismatch == CFReuseTagMismatch = True
  CFReuseMaskUnchanged == CFReuseMaskUnchanged = True
  CFUnloweredOp a == CFUnloweredOp b = a == b
  CFInvalidExchange == CFInvalidExchange = True
  CFInvalidStmt a == CFInvalidStmt b = a == b
  CFInvalidTerminator == CFInvalidTerminator = True
  CFMissingInstruction == CFMissingInstruction = True
  CFMissingSuspension == CFMissingSuspension = True
  CFCallResultNotCapture == CFCallResultNotCapture = True
  CFPathDependentCapture a == CFPathDependentCapture b = a == b
  CFMissingDestinationInstr == CFMissingDestinationInstr = True
  CFInvalidDestinationUse == CFInvalidDestinationUse = True
  CFMissingDestinationEntry == CFMissingDestinationEntry = True
  CFInvalidDestinationEntry == CFInvalidDestinationEntry = True
  CFUnpairedDestinationLoad == CFUnpairedDestinationLoad = True
  CFDestinationEscapesScope == CFDestinationEscapesScope = True
  CFIncompleteDestinationTransfer == CFIncompleteDestinationTransfer = True
  CFDestinationsNeedLinkedCheck == CFDestinationsNeedLinkedCheck = True
  CFMissingSuspensionSource == CFMissingSuspensionSource = True
  CFFrameSlotCountChanged == CFFrameSlotCountChanged = True
  CFBrokenFrameDestination == CFBrokenFrameDestination = True
  CFInvalidFrameRoute == CFInvalidFrameRoute = True
  CFUnmatchedFrameOp == CFUnmatchedFrameOp = True
  _ == _ = False

public export
Show CreditFailure where
  show (CFUnknownCallee fn) = "unknown callee f" ++ show fn
  show CFUnpackSlotMismatch = "unpack projection does not match the cell slot"
  show CFUnpackFieldCount = "unpack must transfer every tracked field once"
  show CFReleaseCarriesFields = "release carries fields"
  show CFResetMissingCell = "reset without a cell"
  show CFReuseTagMismatch = "reuse tag differs from reset"
  show CFReuseMaskUnchanged = "reuse mask lacks unchanged fields"
  show (CFUnloweredOp o) = "unlowered " ++ opName o
  show CFInvalidExchange = "invalid exchange"
  show (CFInvalidStmt o) = "invalid statement " ++ opName o
  show CFInvalidTerminator = "invalid terminator"
  show CFMissingInstruction = "missing instruction"
  show CFMissingSuspension = "missing suspension"
  show CFCallResultNotCapture = "call result is not a capture"
  show (CFPathDependentCapture u) = "path-dependent capture v" ++ show u
  show CFMissingDestinationInstr = "missing destination instruction"
  show CFInvalidDestinationUse = "invalid TRMC constructor or destination use"
  show CFMissingDestinationEntry = "missing destination entry"
  show CFInvalidDestinationEntry = "invalid TRMC entry or public worker"
  show CFUnpairedDestinationLoad = "unpaired destination load"
  show CFDestinationEscapesScope = "destination escapes its scope"
  show CFIncompleteDestinationTransfer = "incomplete TRMC destination transfer"
  show CFDestinationsNeedLinkedCheck = "destinations need a linked ownership check"
  show CFMissingSuspensionSource = "missing suspension source"
  show CFFrameSlotCountChanged = "frame slot changed reference count"
  show CFBrokenFrameDestination = "broken frame destination"
  show CFInvalidFrameRoute = "invalid frame save or restore"
  show CFUnmatchedFrameOp = "unmatched frame operation"

public export
data OwnershipError
  = ErrOwnershipInFunction String OwnershipError
  | ErrUseAfterConsume UOpId
  | ErrConsumeBorrowed UOpId
  | ErrDupLinearCapability UOpId
  | ErrLeakAtTerminator (List UOpId) RegionId
  | ErrBranchOwnershipMismatch RegionId (List UOpId) (List UOpId)
  | ErrPrematureHoleTake UOpId
  | ErrDoubleHoleFillStatic UOpId
  | ErrShallowResetNotUnique UOpId UOpId | ErrShallowResetUnknownTag UOpId UOpId
  | ErrDropTokenNotNonNull UOpId UOpId | ErrUnshareOnKnownUnique UOpId UOpId | ErrUnshareNotShared UOpId UOpId
  | ErrReuseKnownNonNullBadTok UOpId UOpId
  | ErrUnverifiedCredit UOpId CreditFailure
  | ErrUnverifiedEntry RegionId CreditFailure

public export
Eq OwnershipError where
  ErrOwnershipInFunction f a == ErrOwnershipInFunction g b = f == g && a == b
  ErrUseAfterConsume a == ErrUseAfterConsume b = a == b
  ErrConsumeBorrowed a == ErrConsumeBorrowed b = a == b
  ErrDupLinearCapability a == ErrDupLinearCapability b = a == b
  ErrLeakAtTerminator a r1 == ErrLeakAtTerminator b r2 = a == b && r1 == r2
  ErrBranchOwnershipMismatch r1 a1 b1 == ErrBranchOwnershipMismatch r2 a2 b2 = r1 == r2 && a1 == a2 && b1 == b2
  ErrPrematureHoleTake a == ErrPrematureHoleTake b = a == b
  ErrDoubleHoleFillStatic a == ErrDoubleHoleFillStatic b = a == b
  ErrShallowResetNotUnique x y == ErrShallowResetNotUnique a b = x == a && y == b
  ErrShallowResetUnknownTag x y == ErrShallowResetUnknownTag a b = x == a && y == b
  ErrDropTokenNotNonNull x y == ErrDropTokenNotNonNull a b = x == a && y == b
  ErrUnshareOnKnownUnique x y == ErrUnshareOnKnownUnique a b = x == a && y == b
  ErrUnshareNotShared x y == ErrUnshareNotShared a b = x == a && y == b
  ErrReuseKnownNonNullBadTok x y == ErrReuseKnownNonNullBadTok a b = x == a && y == b
  ErrUnverifiedCredit x y == ErrUnverifiedCredit a b = x == a && y == b
  ErrUnverifiedEntry x y == ErrUnverifiedEntry a b = x == a && y == b
  _ == _ = False

public export
Show OwnershipError where
  show (ErrOwnershipInFunction fn err) = "@" ++ fn ++ ": " ++ show err
  show (ErrUseAfterConsume u) = "use of already-consumed owned/linear v" ++ show u
  show (ErrConsumeBorrowed u) = "cannot consume borrowed v" ++ show u
  show (ErrDupLinearCapability u) = "cannot DUP strictly linear capability v" ++ show u
  show (ErrLeakAtTerminator us r) = "leaked owned values " ++ show us ++ " at terminator of r" ++ show r
  show (ErrBranchOwnershipMismatch r a b) = "branch ownership mismatch in r" ++ show r ++ ": " ++ show a ++ " vs " ++ show b
  show (ErrPrematureHoleTake u) = "hole.take before hole.fill on v" ++ show u
  show (ErrDoubleHoleFillStatic u) = "double hole.fill on v" ++ show u

  show (ErrShallowResetNotUnique u c) = "shallow reset v" ++ show u ++ " non-unique v" ++ show c
  show (ErrShallowResetUnknownTag u c) = "shallow reset v" ++ show u ++ " unknown tag v" ++ show c
  show (ErrDropTokenNotNonNull u t) = "drop.token v" ++ show u ++ " non-proven v" ++ show t
  show (ErrUnshareOnKnownUnique u c) = "drop.unshare v" ++ show u ++ " on unique v" ++ show c
  show (ErrUnshareNotShared u c) = "drop.unshare v" ++ show u ++ " lacks sharing evidence for v" ++ show c
  show (ErrReuseKnownNonNullBadTok u t) = "reuse[nonnull] v" ++ show u ++ " non-proven v" ++ show t
  show (ErrUnverifiedCredit u why) = "unverified credit at v" ++ show u ++ " " ++ show why
  show (ErrUnverifiedEntry r why) = "unverified credit at r" ++ show r ++ " " ++ show why

public export
data AdmitError
  = ErrAdmitVerify VerifyError
  | ErrUnterminatedBlock String
  | ErrInvalidPhi String String
  | ErrHelperArity String
  | ErrDuplicateLabel String
  | ErrProgramEntryNeedsNoArgs String
  | ErrInvalidContract String
  | ErrKernelOrigin String

public export
Eq AdmitError where
  ErrUnterminatedBlock a == ErrUnterminatedBlock b = a == b
  ErrInvalidPhi b r == ErrInvalidPhi c s = b == c && r == s
  ErrHelperArity a == ErrHelperArity b = a == b
  ErrAdmitVerify a             == ErrAdmitVerify b             = a == b
  ErrDuplicateLabel a          == ErrDuplicateLabel b          = a == b
  ErrProgramEntryNeedsNoArgs a == ErrProgramEntryNeedsNoArgs b = a == b
  ErrInvalidContract a         == ErrInvalidContract b         = a == b
  ErrKernelOrigin a            == ErrKernelOrigin b            = a == b
  _                            == _                            = False

public export
Show AdmitError where
  show (ErrUnterminatedBlock b) = "unterminated block " ++ b
  show (ErrInvalidPhi b r) = "invalid incoming values for " ++ r ++ " in " ++ b
  show (ErrHelperArity name) = "physical operands disagree with the declared ABI of " ++ name
  show (ErrAdmitVerify e)             = show e
  show (ErrDuplicateLabel name)       = "duplicate function name @" ++ name ++ " in UIRModule"
  show (ErrProgramEntryNeedsNoArgs n) = "program entry @" ++ n ++ " requires arguments"
  show (ErrInvalidContract msg)       = "invalid library contract: " ++ msg
  show (ErrKernelOrigin msg)          = "invalid kernel origin: " ++ msg
