-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Structured missed-optimization diagnostics (`--opt-notes`).
||| Every pass name, subject, applied action, and decline reason is a closed ADT
||| so diagnostics stay typed, exhaustive, and zero-overhead when disabled.
module UOp.Pass.OptNotes

import Data.List
import Data.Maybe
import Data.String
import Linear.ST
import UOp.Arena
import UOp.HashName
import UOp.Op

%hide Prelude.(>>)
%default total

public export
data OptPass
  = PassInline
  | PassLayout
  | PassScalarSplit
  | PassClosureSpec
  | PassBorrow
  | PassPerceusReuse
  | PassTrmc

public export
Eq OptPass where
  PassInline       == PassInline       = True
  PassLayout       == PassLayout       = True
  PassScalarSplit  == PassScalarSplit  = True
  PassClosureSpec  == PassClosureSpec  = True
  PassBorrow       == PassBorrow       = True
  PassPerceusReuse == PassPerceusReuse = True
  PassTrmc         == PassTrmc         = True
  _                == _                = False

public export
Show OptPass where
  show PassInline       = "inline"
  show PassLayout       = "layout"
  show PassScalarSplit  = "scalar-split"
  show PassClosureSpec  = "closure-spec"
  show PassBorrow       = "borrow"
  show PassPerceusReuse = "perceus-reuse"
  show PassTrmc         = "trmc"

public export
data OptSubject
  = SubjFn
  | SubjCallee String
  | SubjParam Nat
  | SubjSum Nat
  | SubjNode UOpId
  | SubjRegion RegionId

public export
Eq OptSubject where
  SubjFn       == SubjFn       = True
  SubjCallee a == SubjCallee b = a == b
  SubjParam a  == SubjParam b  = a == b
  SubjSum a    == SubjSum b    = a == b
  SubjNode a   == SubjNode b   = a == b
  SubjRegion a == SubjRegion b = a == b
  _            == _            = False

public export
Show OptSubject where
  show SubjFn          = "fn"
  show (SubjCallee nm) = "callee=" ++ nm
  show (SubjParam i)   = "param#" ++ show i
  show (SubjSum sid)   = "sum#" ++ show sid
  show (SubjNode u)    = "v" ++ show u
  show (SubjRegion r)  = "r" ++ show r

public export
data UnboxedKind
  = UnboxZeroWord
  | UnboxPureEnum Nat
  | UnboxNullPtrOption
  | UnboxInlineProd Nat Nat
  | UnboxInlineOption Nat Nat
  | UnboxInlineEither Nat

public export
Eq UnboxedKind where
  UnboxZeroWord          == UnboxZeroWord          = True
  UnboxPureEnum a        == UnboxPureEnum b        = a == b
  UnboxNullPtrOption     == UnboxNullPtrOption     = True
  UnboxInlineProd a b    == UnboxInlineProd c d    = a == c && b == d
  UnboxInlineOption a b  == UnboxInlineOption c d  = a == c && b == d
  UnboxInlineEither a    == UnboxInlineEither b    = a == b
  _                      == _                      = False

public export
Show UnboxedKind where
  show UnboxZeroWord           = "zero-word"
  show (UnboxPureEnum n)       = "pure-enum(" ++ show n ++ ")"
  show UnboxNullPtrOption      = "null-ptr-option"
  show (UnboxInlineProd f b)   = "inline-prod(fields=" ++ show f ++ ",bytes=" ++ show b ++ ")"
  show (UnboxInlineOption f b) = "inline-option(fields=" ++ show f ++ ",bytes=" ++ show b ++ ")"
  show (UnboxInlineEither b)   = "inline-either(bytes=" ++ show b ++ ")"

public export
data OptAppliedKind
  = AppInlineTail
  | AppInlineCall
  | AppInlinePeel
  | AppInlineHotBoost
  | AppLayoutUnboxed UnboxedKind
  | AppScalarSplitLoop Nat
  | AppScalarSplitJoin Nat
  | AppClosureSpecialized
  | AppBorrowInferred
  | AppPerceusReuseSame Nat
  | AppPerceusReuseCross Nat
  | AppTrmcLoop
  | AppTrmcWorker

public export
Eq OptAppliedKind where
  AppInlineTail          == AppInlineTail          = True
  AppInlineCall          == AppInlineCall          = True
  AppInlinePeel          == AppInlinePeel          = True
  AppInlineHotBoost      == AppInlineHotBoost      = True
  AppLayoutUnboxed a     == AppLayoutUnboxed b     = a == b
  AppScalarSplitLoop a   == AppScalarSplitLoop b   = a == b
  AppScalarSplitJoin a   == AppScalarSplitJoin b   = a == b
  AppClosureSpecialized  == AppClosureSpecialized  = True
  AppBorrowInferred      == AppBorrowInferred      = True
  AppPerceusReuseSame a  == AppPerceusReuseSame b  = a == b
  AppPerceusReuseCross a == AppPerceusReuseCross b = a == b
  AppTrmcLoop            == AppTrmcLoop            = True
  AppTrmcWorker          == AppTrmcWorker          = True
  _                      == _                      = False

public export
Show OptAppliedKind where
  show AppInlineTail            = "inline-tail"
  show AppInlineCall            = "inline-call"
  show AppInlinePeel            = "inline-peel"
  show AppInlineHotBoost        = "inline-hot-profile"
  show (AppLayoutUnboxed k)     = "unbox(" ++ show k ++ ")"
  show (AppScalarSplitLoop n)   = "scalar-split-loop(fields=" ++ show n ++ ")"
  show (AppScalarSplitJoin n)   = "scalar-split-join(fields=" ++ show n ++ ")"
  show AppClosureSpecialized    = "closure-specialized"
  show AppBorrowInferred        = "borrow-inferred"
  show (AppPerceusReuseSame b)  = "reuse-same(bytes=" ++ show b ++ ")"
  show (AppPerceusReuseCross b) = "reuse-cross(bytes=" ++ show b ++ ")"
  show AppTrmcLoop              = "trmc-loop"
  show AppTrmcWorker            = "trmc-worker"

public export
data OptDeclineReason
  = DeclInlineSelfRec
  | DeclInlineFixed
  | DeclInlineRetained
  | DeclInlineSingleUseBlock
  | DeclInlineHasBlockOp
  | DeclInlineHasJoin
  | DeclInlineMultiUseTooLarge Nat Nat Nat
  | DeclInlineNoExitVal
  | DeclInlineSpliceFailed
  | DeclInlineHistorySeen
  | DeclLayoutCyclic
  | DeclLayoutPinned
  | DeclLayoutTooManyCtors Nat
  | DeclLayoutTooManyFields Nat
  | DeclLayoutTooManyLeaves Nat
  | DeclLayoutTooLargeBytes Nat
  | DeclLayoutFieldNotInlineable
  | DeclLayoutEitherMismatch
  | DeclScalarSplitEscapesWhole
  | DeclScalarSplitArityBudget Nat
  | DeclScalarSplitNotSingleCtor
  | DeclScalarSplitNoConInit
  | DeclClosNotPrivate
  | DeclClosMultiHopForward
  | DeclClosFieldNotAllowed
  | DeclClosMultiUseVal
  | DeclBorrowNonPrivate
  | DeclBorrowFbipReserved Nat
  | DeclBorrowConsumed
  | DeclBorrowTailCycle
  | DeclReuseNoMatchingCon Nat
  | DeclReuseCtorMismatch
  | DeclReuseUnknownTag
  | DeclTrmcNonSumReturn
  | DeclTrmcBlockingOps
  | DeclTrmcNoConsWrap
  | DeclTrmcInterveningStmt Op
  | DeclTrmcNonHoleField

public export
Eq OptDeclineReason where
  DeclInlineSelfRec                 == DeclInlineSelfRec                 = True
  DeclInlineFixed                   == DeclInlineFixed                   = True
  DeclInlineRetained                == DeclInlineRetained                = True
  DeclInlineSingleUseBlock          == DeclInlineSingleUseBlock          = True
  DeclInlineHasBlockOp              == DeclInlineHasBlockOp              = True
  DeclInlineHasJoin                 == DeclInlineHasJoin                 = True
  DeclInlineMultiUseTooLarge a b c  == DeclInlineMultiUseTooLarge d e f  = a == d && b == e && c == f
  DeclInlineNoExitVal               == DeclInlineNoExitVal               = True
  DeclInlineSpliceFailed            == DeclInlineSpliceFailed            = True
  DeclInlineHistorySeen             == DeclInlineHistorySeen             = True
  DeclLayoutCyclic                  == DeclLayoutCyclic                  = True
  DeclLayoutPinned                  == DeclLayoutPinned                  = True
  DeclLayoutTooManyCtors a          == DeclLayoutTooManyCtors b          = a == b
  DeclLayoutTooManyFields a         == DeclLayoutTooManyFields b         = a == b
  DeclLayoutTooManyLeaves a         == DeclLayoutTooManyLeaves b         = a == b
  DeclLayoutTooLargeBytes a         == DeclLayoutTooLargeBytes b         = a == b
  DeclLayoutFieldNotInlineable      == DeclLayoutFieldNotInlineable      = True
  DeclLayoutEitherMismatch          == DeclLayoutEitherMismatch          = True
  DeclScalarSplitEscapesWhole       == DeclScalarSplitEscapesWhole       = True
  DeclScalarSplitArityBudget a      == DeclScalarSplitArityBudget b      = a == b
  DeclScalarSplitNotSingleCtor      == DeclScalarSplitNotSingleCtor      = True
  DeclScalarSplitNoConInit          == DeclScalarSplitNoConInit          = True
  DeclClosNotPrivate                == DeclClosNotPrivate                = True
  DeclClosMultiHopForward           == DeclClosMultiHopForward           = True
  DeclClosFieldNotAllowed           == DeclClosFieldNotAllowed           = True
  DeclClosMultiUseVal               == DeclClosMultiUseVal               = True
  DeclBorrowNonPrivate              == DeclBorrowNonPrivate              = True
  DeclBorrowFbipReserved a          == DeclBorrowFbipReserved b          = a == b
  DeclBorrowConsumed                == DeclBorrowConsumed                = True
  DeclBorrowTailCycle               == DeclBorrowTailCycle               = True
  DeclReuseNoMatchingCon a          == DeclReuseNoMatchingCon b          = a == b
  DeclReuseCtorMismatch             == DeclReuseCtorMismatch             = True
  DeclReuseUnknownTag               == DeclReuseUnknownTag               = True
  DeclTrmcNonSumReturn              == DeclTrmcNonSumReturn              = True
  DeclTrmcBlockingOps               == DeclTrmcBlockingOps               = True
  DeclTrmcNoConsWrap                == DeclTrmcNoConsWrap                = True
  DeclTrmcInterveningStmt a         == DeclTrmcInterveningStmt b         = a == b
  DeclTrmcNonHoleField              == DeclTrmcNonHoleField              = True
  _                                 == _                                 = False

public export
declineTag : OptDeclineReason -> String
declineTag DeclInlineSelfRec                = "inline.self-rec"
declineTag DeclInlineFixed                  = "inline.fixed-abi"
declineTag DeclInlineRetained               = "inline.retained-unique-boundary"
declineTag DeclInlineSingleUseBlock         = "inline.single-use-block"
declineTag DeclInlineHasBlockOp             = "inline.has-block-op"
declineTag DeclInlineHasJoin                = "inline.has-join"
declineTag (DeclInlineMultiUseTooLarge _ _ _) = "inline.multi-use-too-large"
declineTag DeclInlineNoExitVal              = "inline.no-exit-val"
declineTag DeclInlineSpliceFailed           = "inline.splice-failed"
declineTag DeclInlineHistorySeen            = "inline.history-seen"
declineTag DeclLayoutCyclic                 = "layout.cyclic-sum"
declineTag DeclLayoutPinned                 = "layout.pinned-sum"
declineTag (DeclLayoutTooManyCtors _)       = "layout.too-many-ctors"
declineTag (DeclLayoutTooManyFields _)      = "layout.too-many-fields"
declineTag (DeclLayoutTooManyLeaves _)      = "layout.too-many-leaves"
declineTag (DeclLayoutTooLargeBytes _)      = "layout.too-large-bytes"
declineTag DeclLayoutFieldNotInlineable     = "layout.field-not-inlineable"
declineTag DeclLayoutEitherMismatch         = "layout.either-mismatch"
declineTag DeclScalarSplitEscapesWhole      = "scalar-split.escapes-whole"
declineTag (DeclScalarSplitArityBudget _)   = "scalar-split.arity-budget"
declineTag DeclScalarSplitNotSingleCtor     = "scalar-split.not-single-ctor"
declineTag DeclScalarSplitNoConInit         = "scalar-split.no-con-init"
declineTag DeclClosNotPrivate               = "closure-spec.not-private"
declineTag DeclClosMultiHopForward          = "closure-spec.multi-hop-forward"
declineTag DeclClosFieldNotAllowed          = "closure-spec.field-not-allowed"
declineTag DeclClosMultiUseVal              = "closure-spec.multi-use-val"
declineTag DeclBorrowNonPrivate             = "borrow.non-private"
declineTag (DeclBorrowFbipReserved _)       = "borrow.fbip-reserved"
declineTag DeclBorrowConsumed               = "borrow.consumed"
declineTag DeclBorrowTailCycle              = "borrow.tail-cycle"
declineTag (DeclReuseNoMatchingCon _)       = "perceus-reuse.no-matching-con"
declineTag DeclReuseCtorMismatch            = "perceus-reuse.ctor-mismatch"
declineTag DeclReuseUnknownTag              = "perceus-reuse.unknown-tag"
declineTag DeclTrmcNonSumReturn             = "trmc.non-sum-return"
declineTag DeclTrmcBlockingOps              = "trmc.blocking-ops"
declineTag DeclTrmcNoConsWrap               = "trmc.no-cons-wrap"
declineTag (DeclTrmcInterveningStmt _)      = "trmc.intervening-stmt"
declineTag DeclTrmcNonHoleField             = "trmc.non-hole-field"

public export
Show OptDeclineReason where
  show (DeclInlineMultiUseTooLarge c r n) =
    "multi-use-too-large(calls=" ++ show c ++ ",rgns=" ++ show r ++ ",nodes=" ++ show n ++ ")"
  show (DeclLayoutTooManyCtors k) = "too-many-ctors(" ++ show k ++ ")"
  show (DeclLayoutTooManyFields k) = "too-many-fields(" ++ show k ++ ")"
  show (DeclLayoutTooManyLeaves k) = "too-many-leaves(" ++ show k ++ ")"
  show (DeclLayoutTooLargeBytes b) = "too-large-bytes(" ++ show b ++ "B)"
  show (DeclScalarSplitArityBudget k) = "arity-budget(" ++ show k ++ ")"
  show (DeclBorrowFbipReserved sid) = "fbip-reserved(sum#" ++ show sid ++ ")"
  show (DeclReuseNoMatchingCon b) = "no-matching-con(" ++ show b ++ "B)"
  show (DeclTrmcInterveningStmt op) = "intervening-stmt(" ++ opName op ++ ")"
  show r = declineTag r

public export
data OptOutcome
  = OptApplied OptAppliedKind
  | OptDeclined OptDeclineReason

public export
Eq OptOutcome where
  OptApplied a  == OptApplied b  = a == b
  OptDeclined a == OptDeclined b = a == b
  _             == _             = False

public export
Show OptOutcome where
  show (OptApplied k)  = "applied(" ++ show k ++ ")"
  show (OptDeclined r) = "declined(" ++ show r ++ ")"

public export
record OptNote where
  constructor MkOptNote
  pass    : OptPass
  fnName  : String
  subject : OptSubject
  outcome : OptOutcome

public export
Eq OptNote where
  a == b = a.pass == b.pass && a.fnName == b.fnName
        && a.subject == b.subject && a.outcome == b.outcome

public export
Show OptNote where
  show n = "[opt-note] " ++ show n.pass ++ " " ++ n.fnName
        ++ " (" ++ show n.subject ++ "): " ++ show n.outcome

||| Notes are on for each function whose name contains the given part.
||| Every name contains the empty part.
public export
data OptNotesConfig
  = OptNotesOff
  | OptNotesOn String

public export
Eq OptNotesConfig where
  OptNotesOff  == OptNotesOff  = True
  OptNotesOn a == OptNotesOn b = a == b
  _            == _            = False

public export
data OptNotesTarget
  = OptNotesNone
  | OptNotesStderr String
  | OptNotesFile String String

public export
Eq OptNotesTarget where
  OptNotesNone       == OptNotesNone       = True
  OptNotesStderr a   == OptNotesStderr b   = a == b
  OptNotesFile p1 f1 == OptNotesFile p2 f2 = p1 == p2 && f1 == f2
  _                  == _                  = False

public export
optNotesConfigOf : OptNotesTarget -> OptNotesConfig
optNotesConfigOf OptNotesNone       = OptNotesOff
optNotesConfigOf (OptNotesStderr f) = OptNotesOn f
optNotesConfigOf (OptNotesFile _ f) = OptNotesOn f

public export
optNotesEnabled : OptNotesConfig -> Bool
optNotesEnabled OptNotesOff    = False
optNotesEnabled (OptNotesOn _) = True

public export
optNotesMatches : OptNotesConfig -> String -> Bool
optNotesMatches OptNotesOff _ = False
optNotesMatches (OptNotesOn part) name = fastHasSubstr part name

public export
record OptNoteLog (0 s : Type) where
  constructor MkOptNoteLog
  cfg : OptNotesConfig
  buf : STVec s OptNote

public export
newOptNoteLog : OptNotesConfig -> ST s (OptNoteLog s)
newOptNoteLog cfg = do
  v <- newSTVec (if optNotesEnabled cfg then 64 else 0)
  pure (MkOptNoteLog cfg v)

public export
emitOptNoteST : OptNoteLog s -> OptPass -> String -> OptSubject -> OptOutcome -> ST s ()
emitOptNoteST log pass fn subj out =
  whenST (optNotesMatches log.cfg fn) $ do
    _ <- pushSTVec log.buf (MkOptNote pass fn subj out)
    pure ()

public export
readOptNotesST : OptNoteLog s -> ST s (List OptNote)
readOptNotesST log =
  ifST (optNotesEnabled log.cfg) (toListSTVec log.buf) (pure [])

-- Compact report renderer with decline-reason histogram + per-function detail.
incCount : String -> List (String, Nat) -> List (String, Nat)
incCount k [] = [(k, 1)]
incCount k ((x, n) :: xs) = if k == x then (x, S n) :: xs else (x, n) :: incCount k xs

insertDesc : (String, Nat) -> List (String, Nat) -> List (String, Nat)
insertDesc x [] = [x]
insertDesc x@(k, n) (y@(k2, m) :: rest) =
  if n > m || (n == m && k <= k2) then x :: y :: rest else y :: insertDesc x rest

sortCounts : List (String, Nat) -> List (String, Nat)
sortCounts = foldl (flip insertDesc) []

public export
renderOptNotesReport : List OptNote -> String
renderOptNotesReport notes =
  let (appliedCnt, declinedCnt, hist) = tally 0 0 [] notes
      sortedHist = sortCounts hist
      header = "=== idris-llvm opt-notes summary (total=" ++ show (appliedCnt + declinedCnt)
            ++ ", applied=" ++ show appliedCnt ++ ", declined=" ++ show declinedCnt ++ ") ===\n"
      histLines = map (\(k, c) => "  " ++ show c ++ "  " ++ k ++ "\n") sortedHist
      detailHdr = "=== opt-notes details ===\n"
      detailLines = map (\n => show n ++ "\n") notes
  in fastConcat (header :: histLines ++ (detailHdr :: detailLines))
  where
    tally : Nat -> Nat -> List (String, Nat) -> List OptNote -> (Nat, Nat, List (String, Nat))
    tally a d h [] = (a, d, h)
    tally a d h (n :: ns) = case n.outcome of
      OptApplied _  => tally (S a) d h ns
      OptDeclined r => tally a (S d) (incCount (declineTag r) h) ns
