-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Direct-style linear indexed-cursor parser engine over flat `TokenTape`.
|||
||| Runs plain first-order linear state transitions (`PState n rem -> PRes n c rem a`)
||| with zero-alloc `Expected` error descriptors, O(1) rollback marks, tail-recursive
||| repetition loops, and 3-instruction layout primitives.
module Parser.Cursor

import Array
import Control.WellFounded
import Core.FC
import Core.Name
import Core.WithData
import Data.Bits
import Data.Bool
import Data.List
import public Data.List1
import Data.Nat
import Data.Nat.Order.Properties
import Data.Singleton
import Data.So
import Idris.Syntax.Pragmas
import Idris.Syntax.Tree
import Libraries.Text.Bounded
import Linear.Notation
import Linear.Vec
import Parser.Lexer.Pragma
import Parser.Lexer.Reserved
import Parser.Lexer.Tape
import public Parser.Warning

%default total

------------------------------------------------------------------------------
-- Errors (zero eager string allocation on backtracking failures)
------------------------------------------------------------------------------

public export
data ParsingError = Error String (Maybe Bounds)

public export
ParsingWarnings : Type
ParsingWarnings = List (Maybe Bounds, ParseWarning)

public export
data Commitment = Open | Committed

public export
data Severity = Recoverable | Fatal

public export
data Expected
  = ExpMsg String
  | ExpEndOfInput
  | ExpSym Reserved
  | ExpKw Keyword
  | ExpKnown Known
  | ExpKnownSym Known
  | ExpPragma KwPragma
  | ExpIdent
  | ExpOp
  | ExpConstant
  | ExpInt
  | ExpStr
  | ExpStrBegin
  | ExpMultiStrBegin
  | ExpStrEnd
  | ExpInterpBegin
  | ExpInterpEnd
  | ExpDoc
  | ExpDotIdent
  | ExpHole
  | ExpNamespaced
  | ExpAnyKw
  | ExpDebugInfo
  | ExpCGDir
  | ExpEndOfBlock
  | ExpNotEndOfBlock
  | ExpInvalidIndent
  | ExpUnexpectedEOF
  | ExpCantUseReserved Reserved
  | ExpCantUseReservedName Ident
  | ExpNeedCap Ident
  | ExpMustContinue (Maybe String)
  | ExpReservedIdent

public export
record PError where
  constructor MkPError
  expected : Expected
  errLoc   : Maybe Bounds

export
renderExpected : Expected -> String
renderExpected (ExpMsg s)                 = s
renderExpected ExpEndOfInput              = "End of input"
renderExpected (ExpSym r)                 = "Expected '" ++ reservedText r ++ "'"
renderExpected (ExpKw k)                  = "Expected '" ++ keywordText k ++ "'"
renderExpected (ExpKnown k)               = "Expected " ++ spelling k
renderExpected (ExpKnownSym k)            = "Expected '" ++ spelling k ++ "'"
renderExpected (ExpPragma k)              = "Expected pragma " ++ spelling k
renderExpected ExpIdent                   = "Expected name"
renderExpected ExpOp                      = "Expected operator"
renderExpected ExpConstant                = "Expected constant"
renderExpected ExpInt                     = "Expected integer literal"
renderExpected ExpStr                     = "Expected string literal"
renderExpected ExpStrBegin                = "Expected string begin"
renderExpected ExpMultiStrBegin           = "Expected multiline string begin"
renderExpected ExpStrEnd                  = "Expected string end"
renderExpected ExpInterpBegin             = "Expected string interp begin"
renderExpected ExpInterpEnd               = "Expected string interp end"
renderExpected ExpDoc                     = "Expected documentation comment"
renderExpected ExpDotIdent                = "Expected dot+identifier"
renderExpected ExpHole                    = "Expected hole name"
renderExpected ExpNamespaced              = "Expected namespaced name"
renderExpected ExpAnyKw                   = "Expected a keyword"
renderExpected ExpDebugInfo               = "Expected a magic debug info directive"
renderExpected ExpCGDir                   = "Expected CG directive"
renderExpected ExpEndOfBlock              = "Expected end of block"
renderExpected ExpNotEndOfBlock           = "Not the end of a block entry"
renderExpected ExpInvalidIndent           = "Invalid indentation"
renderExpected ExpUnexpectedEOF           = "Unexpected end of expression"
renderExpected (ExpCantUseReserved r)     = "Can't use reserved symbol " ++ reservedText r
renderExpected (ExpCantUseReservedName i) = "Can't use reserved name " ++ i.text
renderExpected (ExpNeedCap i)             = "Expected a capitalised identifier, got: " ++ i.text
renderExpected (ExpMustContinue Nothing)  = "Unexpected end of expression"
renderExpected (ExpMustContinue (Just s)) = "Expected '" ++ s ++ "'"
renderExpected ExpReservedIdent           = "Expected reserved identifier"

export
renderPError : PError -> ParsingError
renderPError (MkPError e l) = Error (renderExpected e) l

------------------------------------------------------------------------------
-- Erased step proofs (`Step True` guarantees strict `<`; `Step False` allows `=`)
------------------------------------------------------------------------------

public export
data Step : Bool -> Nat -> Nat -> Type where
  StepSame : Step False rem rem
  StepLt   : (0 lt : LT rem' rem) -> Step c rem' rem

public export %inline
0 stepLte : Step c lo hi -> LTE lo hi
stepLte StepSame    = reflexive
stepLte (StepLt lt) = lteSuccLeft lt

public export %inline
0 stepLt : Step True lo hi -> LT lo hi
stepLt (StepLt lt) = lt

public export %inline
0 ltLe : LTE lo mid -> LT mid hi -> LT lo hi
ltLe le lt = transitive (LTESucc le) lt

public export %inline
0 stepWeaken : Step c rem' rem -> Step False rem' rem
stepWeaken StepSame    = StepSame
stepWeaken (StepLt lt) = StepLt lt

public export %inline
0 stepAdd : {0 c1, c2 : Bool} ->
            Step c1 mid hi -> Step c2 lo mid -> Step (c1 || c2) lo hi
stepAdd StepSame    StepSame    = StepSame
stepAdd StepSame    (StepLt lt) = StepLt lt
stepAdd (StepLt lt) StepSame    = StepLt lt
stepAdd (StepLt l1) (StepLt l2) = StepLt (transitive l2 (lteSuccLeft l1))

public export %inline
0 stepAddF : Step False mid hi -> Step True lo mid -> Step False lo hi
stepAddF StepSame    (StepLt lt) = StepLt lt
stepAddF (StepLt l1) (StepLt l2) = StepLt (transitive l2 (lteSuccLeft l1))

public export %inline
0 stepAltL : {0 c1, c2 : Bool} -> Step c1 lo hi -> Step (c1 && c2) lo hi
stepAltL {c2 = False} StepSame    = StepSame
stepAltL {c2 = True}  StepSame    = StepSame
stepAltL              (StepLt lt) = StepLt lt

public export %inline
0 stepAltR : {0 c1, c2 : Bool} -> Step c2 lo hi -> Step (c1 && c2) lo hi
stepAltR {c1 = False} StepSame    = StepSame
stepAltR {c1 = True}  StepSame    = StepSame
stepAltR              (StepLt lt) = StepLt lt

public export
0 stepAcc : (0 acc : Accessible LT hi) -> (0 lt : LT lo hi) -> Accessible LT lo
stepAcc (Access rec) lt = rec lo lt

public export
0 stepAccLe : (0 acc : Accessible LT hi) -> (0 le : LTE lo hi) -> Accessible LT lo
stepAccLe acc le = Access (\y, lt => stepAcc acc (transitive lt le))

-- Arithmetic proof for advancing `pos` by 1 when `pos < n` and `pos + rem = n`.
0 plusMinusInv : (p, n : Nat) -> LTE p n -> p + minus n p = n
plusMinusInv p n le = trans (plusCommutative p (minus n p)) (plusMinusLte p n le)

0 remEqMinus : (pos, rem, n : Nat) -> pos + rem = n -> rem = minus n pos
remEqMinus Z rem n eq = rewrite sym eq in rewrite minusZeroRight rem in Refl
remEqMinus (S p) rem Z eq = absurd eq
remEqMinus (S p) rem (S .(p + rem)) Refl = remEqMinus p rem (p + rem) Refl

0 stepMinusLt : (pos, n : Nat) -> LT pos n -> LT (minus n (S pos)) (minus n pos)
stepMinusLt Z (S k) _ = rewrite minusZeroRight k in reflexive
stepMinusLt (S p) (S k) (LTESucc lt) = stepMinusLt p k lt
stepMinusLt _ Z lt = absurd lt

0 stepLtRem : (pos, rem, n : Nat) -> pos + rem = n -> LT pos n -> LT (minus n (S pos)) rem
stepLtRem pos rem n inv lt =
  replace {p = \m => LT (minus n (S pos)) m} (sym (remEqMinus pos rem n inv)) (stepMinusLt pos n lt)

------------------------------------------------------------------------------
-- Read-only environment + Linear mutable cursor state + PRes
------------------------------------------------------------------------------

||| Read-only parse environment (unrestricted: safe to read anywhere without
||| touching linear `PState`).
public export
record PRead (n : Nat) where
  constructor MkPRead
  tape   : TokenTape n
  origin : OriginDesc

||| Linear parser cursor state at erased remaining-token count `rem`
||| (`pos + rem = n`). All mutable structures update in-place and roll back in O(1).
public export
data PState : (0 n : Nat) -> (0 rem : Nat) -> Type where
  MkPS :
    {0 p, w : Nat}
    -> (pos     : Nat)
    -> (0 inv   : pos + rem = n)
    -> (com     : Commitment)
    -> (1 ast   : AstBuilder)
    -> (1 prags : Vec p PragmaUse)
    -> (1 warns : Vec w (Maybe Bounds, ParseWarning))
    -> PState n rem

||| Outcome of running a direct-style parser step.
public export
data PRes : (0 n : Nat) -> (0 c : Bool) -> (0 rem : Nat) -> Type -> Type where
  POk  : {0 rem' : Nat} -> (0 step : Step c rem' rem) ->
         (1 st : PState n rem') -> (val : a) -> PRes n c rem a
  PErr : {0 rem' : Nat} -> (1 st : PState n rem') ->
         (sev : Severity) -> (errs : List1 PError) -> PRes n c rem a

||| Outcome of a zero-token lookahead/layout check (preserves `rem` identically!).
public export
data PCheck : (0 n : Nat) -> (0 rem : Nat) -> Type where
  COk  : (1 st : PState n rem) -> PCheck n rem
  CErr : (1 st : PState n rem) -> (sev : Severity) -> (errs : List1 PError) -> PCheck n rem

||| O(1) rollback snapshot for speculative choice (`alt`).
public export
record Mark (0 n : Nat) (0 rem : Nat) where
  constructor MkMark
  savedPos : Nat
  0 savedInv : savedPos + rem = n
  outerCom : Commitment
  astMark  : AstMark
  pragMark : Nat
  warnMark : Nat

------------------------------------------------------------------------------
-- O(1) state inspection, AST/pragma/warning mutation, and rollback
------------------------------------------------------------------------------

export %inline
getPos : (1 _ : PState n rem) -> Res Nat (const (PState n rem))
getPos (MkPS pos inv com ast ps ws) = pos # MkPS pos inv com ast ps ws

export %inline
commitSt : (1 _ : PState n rem) -> PState n rem
commitSt (MkPS pos inv _ ast ps ws) = MkPS pos inv Committed ast ps ws

export %inline
pushAst : NodeOf Id -> (1 _ : PState n rem) -> Res (Id x) (const (PState n rem))
pushAst nd (MkPS pos inv com ast ps ws) =
  case pushNode nd ast of
    nid # ast' => nid # MkPS pos inv com ast' ps ws

export %inline
pushAstApp : FC -> Id FTerm -> Id FTerm -> (1 _ : PState n rem) -> Res (Id FTerm) (const (PState n rem))
pushAstApp fc f a (MkPS pos inv com ast ps ws) =
  case pushApp fc f a ast of
    nid # ast' => nid # MkPS pos inv com ast' ps ws

export %inline
pushAstImplicit : FC -> (1 _ : PState n rem) -> Res (Id FTerm) (const (PState n rem))
pushAstImplicit fc (MkPS pos inv com ast ps ws) =
  case pushImplicit fc ast of
    nid # ast' => nid # MkPS pos inv com ast' ps ws

export %inline
pushAstInfer : FC -> (1 _ : PState n rem) -> Res (Id FTerm) (const (PState n rem))
pushAstInfer fc (MkPS pos inv com ast ps ws) =
  case pushInfer fc ast of
    nid # ast' => nid # MkPS pos inv com ast' ps ws

export %inline
pushAstType : FC -> (1 _ : PState n rem) -> Res (Id FTerm) (const (PState n rem))
pushAstType fc (MkPS pos inv com ast ps ws) =
  case pushType fc ast of
    nid # ast' => nid # MkPS pos inv com ast' ps ws

export %inline
checkImplicitAst : OriginDesc -> Id FTerm -> (1 _ : PState n rem) -> Res (Maybe FC) (const (PState n rem))
checkImplicitAst orig i (MkPS pos inv com ast ps ws) =
  case implicitAtAst orig i ast of
    mfc # ast' => mfc # MkPS pos inv com ast' ps ws

export %inline
pushPragma : PragmaUse -> (1 _ : PState n rem) -> PState n rem
pushPragma u (MkPS pos inv com ast ps ws) = MkPS pos inv com ast (push ps u) ws

export %inline
pushWarn : Maybe Bounds -> ParseWarning -> (1 _ : PState n rem) -> PState n rem
pushWarn mb w (MkPS pos inv com ast ps ws) = MkPS pos inv com ast ps (push ws (mb, w))

trimVec : (keep : Nat) -> (1 _ : Vec m a) -> Res Nat (\k => Vec k a)
trimVec keep v =
  case Linear.Vec.size v of
    Val cur # v' =>
      if keep == cur then cur # v'
      else
        case choose (keep < S cur) of
          Left le => keep # Linear.Vec.truncate keep (fromLteSucc (ltOpReflectsLT keep (S cur) le)) v'
          Right _ => cur # v'

export
saveMark : (1 _ : PState n rem) -> Res (Mark n rem) (const (PState n rem))
saveMark (MkPS pos inv com ast ps ws) =
  case markAst ast of
    am # ast' => case Linear.Vec.size ps of
      Val pN # ps' => case Linear.Vec.size ws of
        Val wN # ws' =>
          MkMark pos inv com am pN wN # MkPS pos inv Open ast' ps' ws'

export
restoreMark : Mark n rem -> (1 _ : PState n rem') -> PState n rem
restoreMark (MkMark sPos sInv _ am pN wN) (MkPS _ _ _ ast ps ws) =
  case trimVec pN ps of
    _ # ps' => case trimVec wN ws of
      _ # ws' => MkPS sPos sInv Open (rollbackAst am ast) ps' ws'

export %inline
leaveMark : Mark n rem -> (1 _ : PState n rem') -> PState n rem'
leaveMark (MkMark _ _ outer _ _ _) (MkPS pos inv _ ast ps ws) =
  MkPS pos inv outer ast ps ws

------------------------------------------------------------------------------
-- Span & FC helpers over PRead (zero intermediate Bounds unioning!)
------------------------------------------------------------------------------

export %inline
spanBounds : {n : Nat} -> PRead n -> (startPos, endPos : Nat) -> Maybe Bounds
spanBounds env sPos ePos =
  if sPos < ePos
    then Just (lcBounds (tapeStartLC env.tape sPos) (tapeEndLC env.tape (minus ePos 1)))
    else Nothing

export %inline
spanWithBounds : {n : Nat} -> PRead n -> (startPos, endPos : Nat) -> a -> WithBounds a
spanWithBounds env sPos ePos v =
  if sPos < ePos
    then Relevant v (lcBounds (tapeStartLC env.tape sPos) (tapeEndLC env.tape (minus ePos 1)))
    else Irrelevant v

export %inline
spanFC : {n : Nat} -> PRead n -> (startPos, endPos : Nat) -> FC
spanFC env sPos ePos =
  if sPos < ePos
    then MkFC env.origin (unpackPos (tapeStartLC env.tape sPos))
                         (unpackPos (tapeEndLC env.tape (minus ePos 1)))
    else EmptyFC

export %inline
tokFC : {n : Nat} -> PRead n -> (pos : Nat) -> FC
tokFC env pos =
  MkFC env.origin (unpackPos (tapeStartLC env.tape pos))
                  (unpackPos (tapeEndLC env.tape pos))

export %inline
curPosLoc : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> Res (Maybe Bounds) (const (PState n rem))
curPosLoc env (MkPS pos inv com ast ps ws) =
  tapeBounds env.tape pos # MkPS pos inv com ast ps ws

------------------------------------------------------------------------------
-- Primitive token steps and failures
------------------------------------------------------------------------------

export %inline
pureOk : a -> (1 _ : PState n rem) -> PRes n False rem a
pureOk v st = POk StepSame st v

export %inline
weakenRes : {0 c : Bool} -> (1 _ : PRes n c rem a) -> PRes n False rem a
weakenRes (POk step st v) = POk (stepWeaken step) st v
weakenRes (PErr st sev es) = PErr st sev es

export %inline
failExp : {n : Nat} -> {0 r, rem : Nat} -> Expected -> PRead n -> (1 _ : PState n r) -> PRes n c rem a
failExp e env (MkPS pos inv com ast ps ws) =
  PErr (MkPS pos inv com ast ps ws) Recoverable (MkPError e (tapeBounds env.tape pos) ::: [])

export %inline
failAt : {0 r, rem : Nat} -> Maybe Bounds -> Expected -> (1 _ : PState n r) -> PRes n c rem a
failAt loc e st = PErr st Recoverable (MkPError e loc ::: [])

export %inline
fatalExp : {n : Nat} -> {0 r, rem : Nat} -> Expected -> PRead n -> (1 _ : PState n r) -> PRes n c rem a
fatalExp e env (MkPS pos inv com ast ps ws) =
  PErr (MkPS pos inv com ast ps ws) Fatal (MkPError e (tapeBounds env.tape pos) ::: [])

export %inline
fatalAt : {n : Nat} -> {0 r, rem : Nat} -> Maybe Bounds -> Expected -> PRead n -> (1 _ : PState n r) -> PRes n c rem a
fatalAt (Just b) e _   st = PErr st Fatal (MkPError e (Just b) ::: [])
fatalAt Nothing  e env (MkPS pos inv com ast ps ws) =
  PErr (MkPS pos inv com ast ps ws) Fatal (MkPError e (tapeBounds env.tape pos) ::: [])

export %inline
failMsg : {n : Nat} -> {0 r, rem : Nat} -> String -> PRead n -> (1 _ : PState n r) -> PRes n c rem a
failMsg s = failExp (ExpMsg s)

export %inline
fatalMsg : {n : Nat} -> {0 r, rem : Nat} -> String -> PRead n -> (1 _ : PState n r) -> PRes n c rem a
fatalMsg s = fatalExp (ExpMsg s)

export %inline
failLocMsg : {n : Nat} -> {0 r, rem : Nat} -> Maybe Bounds -> String -> PRead n -> (1 _ : PState n r) -> PRes n c rem a
failLocMsg (Just b) s _   st = failAt (Just b) (ExpMsg s) st
failLocMsg Nothing  s env st = failExp (ExpMsg s) env st

export %inline
fatalLocMsg : {n : Nat} -> {0 r, rem : Nat} -> Maybe Bounds -> String -> PRead n -> (1 _ : PState n r) -> PRes n c rem a
fatalLocMsg loc s = fatalAt loc (ExpMsg s)

||| Advance cursor by 1 token, returning the consumed token index `pos` and an
||| erased proof `LT rem' rem`.
export %inline
stepToken : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Nat
stepToken {n} env (MkPS pos inv com ast ps ws) =
  case choose (pos < n) of
    Left lt =>
      let 0 posLt : LT pos n = ltOpReflectsLT pos n lt
          0 inv' : (S pos + minus n (S pos) = n) = plusMinusInv (S pos) n posLt
          0 step : LT (minus n (S pos)) rem = stepLtRem pos rem n inv posLt
      in POk (StepLt step) (MkPS (S pos) inv' com ast ps ws) pos
    Right _ =>
      PErr (MkPS pos inv com ast ps ws) Recoverable (MkPError ExpEndOfInput Nothing ::: [])

||| Match an exact 1-byte `TokTag` and advance, returning the consumed token index.
export %inline
expectTag : {n : Nat} -> TokTag -> Expected -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Nat
expectTag {n} want err env (MkPS pos inv com ast ps ws) =
  case choose (pos < n) of
    Left lt =>
      let f = natToFinLt pos @{lt} in
      if index1 env.tape.tags f == want then
        let 0 posLt : LT pos n = ltOpReflectsLT pos n lt
            0 inv' : (S pos + minus n (S pos) = n) = plusMinusInv (S pos) n posLt
            0 step : LT (minus n (S pos)) rem = stepLtRem pos rem n inv posLt
        in POk (StepLt step) (MkPS (S pos) inv' com ast ps ws) pos
      else
        let b = lcBounds (index1 env.tape.startLC f) (index1 env.tape.endLC f) in
        PErr (MkPS pos inv com ast ps ws) Recoverable (MkPError err (Just b) ::: [])
    Right _ =>
      PErr (MkPS pos inv com ast ps ws) Recoverable (MkPError ExpEndOfInput Nothing ::: [])

export %inline
expectSym : {n : Nat} -> Reserved -> PRead n -> (1 _ : PState n rem) -> PRes n True rem ()
expectSym r env st = case expectTag (reservedTokTag r) (ExpSym r) env st of
  POk step st' _ => POk step st' ()
  PErr st' sev es => PErr st' sev es

export %inline
expectKw : {n : Nat} -> Keyword -> PRead n -> (1 _ : PState n rem) -> PRes n True rem ()
expectKw k env st = case expectTag (keywordTokTag k) (ExpKw k) env st of
  POk step st' _ => POk step st' ()
  PErr st' sev es => PErr st' sev es

------------------------------------------------------------------------------
-- Choice, commit, fatal, bounds, warning combinators (exact Core.idr parity)
------------------------------------------------------------------------------

export %inline
mustWorkRes : (1 _ : PRes n c rem a) -> PRes n c rem a
mustWorkRes (POk step st v) = POk step st v
mustWorkRes (PErr st _ es)  = PErr st Fatal es

export %inline
tryRes : (1 _ : PRes n c rem a) -> PRes n c rem a
tryRes (POk step st v) = POk step st v
tryRes (PErr st _ es)  = PErr st Recoverable es

||| Speculative alternative with `Commitment`/`Severity`/error-merging and O(1) rollback.
export %inline
alt0 : {0 c1, c2 : Bool} ->
       (1 st : PState n rem) ->
       ((1 _ : PState n rem) -> PRes n c1 rem a) ->
       ((1 _ : PState n rem) -> PRes n c2 rem a) ->
       PRes n (c1 && c2) rem a
alt0 st f g =
  case saveMark st of
    m # st0 =>
      case f st0 of
        POk s1 st1 v1 => POk (stepAltL {c1} {c2} s1) (leaveMark m st1) v1
        PErr (MkPS p1 i1 Open ast1 ps1 ws1) Recoverable errs1 =>
          let stRest = restoreMark m (MkPS p1 i1 Open ast1 ps1 ws1) in
          case g stRest of
            POk s2 st2 v2 => POk (stepAltR {c1} {c2} s2) (leaveMark m st2) v2
            PErr (MkPS p2 i2 Open ast2 ps2 ws2) Recoverable errs2 =>
              PErr (leaveMark m (MkPS p2 i2 Open ast2 ps2 ws2)) Recoverable (errs1 ++ errs2)
            PErr st2 sev2 errs2 =>
              PErr st2 sev2 errs2
        PErr st1 sev1 errs1 =>
          PErr (leaveMark m st1) sev1 errs1

||| Consuming alternative (`c1 = True, c2 = True`, the 95% common case).
export %inline
alt : (1 st : PState n rem) ->
      ((1 _ : PState n rem) -> PRes n True rem a) ->
      ((1 _ : PState n rem) -> PRes n True rem a) ->
      PRes n True rem a
alt = alt0 {c1 = True} {c2 = True}

export %inline
optWith : a -> (1 st : PState n rem) ->
          ((1 _ : PState n rem) -> PRes n True rem a) -> PRes n False rem a
optWith def st f = alt0 {c1 = True} {c2 = False} st f (\s => POk StepSame s def)

export %inline
optMaybe : (1 st : PState n rem) ->
           ((1 _ : PState n rem) -> PRes n True rem a) -> PRes n False rem (Maybe a)
optMaybe st f =
  alt0 {c1 = True} {c2 = False} st
    (\s => case f s of
             POk sp s' v => POk sp s' (Just v)
             PErr s' sev es => PErr s' sev es)
    (\s => POk StepSame s Nothing)

export %inline
altEither : (1 st : PState n rem) ->
            ((1 _ : PState n rem) -> PRes n True rem a) ->
            ((1 _ : PState n rem) -> PRes n True rem b) ->
            PRes n True rem (Either a b)
altEither st f g =
  alt st
    (\s => case f s of { POk sp s' v => POk sp s' (Left v);  PErr s' sev es => PErr s' sev es })
    (\s => case g s of { POk sp s' v => POk sp s' (Right v); PErr s' sev es => PErr s' sev es })

export %inline
withBounds0 : {n : Nat} -> {0 c : Bool} -> PRead n -> (1 st : PState n rem) ->
              ((1 _ : PState n rem) -> PRes n c rem a) -> PRes n c rem (WithBounds a)
withBounds0 env st f =
  case getPos st of
    sPos # st0 =>
      case f st0 of
        POk sp st1 v =>
          case getPos st1 of
            ePos # st2 => POk sp st2 (spanWithBounds env sPos ePos v)
        PErr st1 sev es => PErr st1 sev es

export %inline
withBounds : {n : Nat} -> PRead n -> (1 st : PState n rem) ->
             ((1 _ : PState n rem) -> PRes n True rem a) -> PRes n True rem (WithBounds a)
withBounds = withBounds0 {c = True}

export %inline
withFC0 : {n : Nat} -> {0 c : Bool} -> PRead n -> (1 st : PState n rem) ->
          ((1 _ : PState n rem) -> PRes n c rem a) -> PRes n c rem (WithFC a)
withFC0 env st f =
  case getPos st of
    sPos # st0 =>
      case f st0 of
        POk sp st1 v =>
          case getPos st1 of
            ePos # st2 => POk sp st2 (MkFCVal (spanFC env sPos ePos) v)
        PErr st1 sev es => PErr st1 sev es

export %inline
withFC : {n : Nat} -> PRead n -> (1 st : PState n rem) ->
         ((1 _ : PState n rem) -> PRes n True rem a) -> PRes n True rem (WithFC a)
withFC = withFC0 {c = True}

export %inline
withWarn0 : {n : Nat} -> {0 c : Bool} -> ParseWarning -> PRead n -> (1 st : PState n rem) ->
            ((1 _ : PState n rem) -> PRes n c rem a) -> PRes n c rem a
withWarn0 warn env st f =
  case getPos st of
    sPos # st0 =>
      case f st0 of
        POk sp st1 v =>
          case getPos st1 of
            ePos # st2 => POk sp (pushWarn (spanBounds env sPos ePos) warn st2) v
        PErr st1 sev es => PErr st1 sev es

export %inline
withWarn : {n : Nat} -> ParseWarning -> PRead n -> (1 st : PState n rem) ->
           ((1 _ : PState n rem) -> PRes n True rem a) -> PRes n True rem a
withWarn = withWarn0 {c = True}

export %inline
mustWorkBecause0 : {n : Nat} -> {0 c : Bool} -> Maybe Bounds -> String -> PRead n ->
                   (1 st : PState n rem) -> ((1 _ : PState n rem) -> PRes n c rem a) -> PRes n c rem a
mustWorkBecause0 {c} loc msg env st f =
  rewrite sym (andSameNeutral c) in
  alt0 st f (fatalLocMsg loc msg env)

export %inline
mustWorkBecause : {n : Nat} -> Maybe Bounds -> String -> PRead n ->
                  (1 st : PState n rem) -> ((1 _ : PState n rem) -> PRes n True rem a) -> PRes n True rem a
mustWorkBecause = mustWorkBecause0 {c = True}

export %inline
mustFailBecause : {n : Nat} -> String -> PRead n -> (1 st : PState n rem) ->
                  ((1 _ : PState n rem) -> PRes n True rem a) -> PRes n False rem ()
mustFailBecause msg env st f =
  alt0 {c1 = False} {c2 = False} st
    (\s => case withBounds env s f of
             POk _ s' wb =>
               case wb.bounds of
                 Just b  => PErr s' Fatal (MkPError (ExpMsg msg) (Just b) ::: [])
                 Nothing => case curPosLoc env s' of
                   mb # s'' => PErr s'' Fatal (MkPError (ExpMsg msg) mb ::: [])
             PErr s' sev es => PErr s' sev es)
    (\s => POk StepSame s ())

------------------------------------------------------------------------------
-- Tail-recursive repetition loops (bound-indexed for total callbacks!)
------------------------------------------------------------------------------

||| Repeat a consuming parser zero or more times using a tail-recursive `SnocList`.
export
parseMany : {0 bound, rem : Nat} ->
            (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
            (1 st : PState n rem) ->
            ({0 r : Nat} -> (0 leStep : LTE r rem) -> (1 _ : PState n r) -> PRes n True r a) ->
            PRes n False rem (List a)
parseMany acc le st item = go [<] StepSame (stepAccLe acc le) st
  where
    go : {0 cur : Nat} -> SnocList a -> (0 sp : Step False cur rem) ->
         (0 _ : Accessible LT cur) -> (1 _ : PState n cur) -> PRes n False rem (List a)
    go sn sp (Access rec) s =
      case saveMark s of
        m # s0 =>
          case item (stepLte sp) s0 of
            POk sp1 s1 v =>
              go (sn :< v) (stepAddF sp sp1) (rec _ (stepLt sp1)) (leaveMark m s1)
            PErr (MkPS p1 i1 Open ast1 ps1 ws1) Recoverable _ =>
              let sRest = leaveMark m (restoreMark m (MkPS p1 i1 Open ast1 ps1 ws1)) in
              POk sp sRest (sn <>> [])
            PErr s1 sev es =>
              PErr (leaveMark m s1) sev es

export
parseSome : {0 bound, rem : Nat} ->
            (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
            (1 st : PState n rem) ->
            ({0 r : Nat} -> (0 leStep : LTE r rem) -> (1 _ : PState n r) -> PRes n True r a) ->
            PRes n True rem (List1 a)
parseSome acc le st item =
  case item reflexive st of
    POk sp1 st1 x =>
      let 0 lt1 = stepLt sp1 in
      case parseMany acc (transitive (lteSuccLeft lt1) le) st1 (\leStep, s' => item (transitive leStep (lteSuccLeft lt1)) s') of
        POk sp2 st2 xs => POk (stepAdd sp1 sp2) st2 (x ::: xs)
        PErr st2 sev es => PErr st2 sev es
    PErr st1 sev es => PErr st1 sev es

export
parseSepBy1 : {0 bound, rem : Nat} ->
              (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
              (1 st : PState n rem) ->
              ({0 r : Nat} -> (1 _ : PState n r) -> PRes n True r s) ->
              ({0 r : Nat} -> (0 leStep : LTE r rem) -> (1 _ : PState n r) -> PRes n True r a) ->
              PRes n True rem (List1 a)
parseSepBy1 acc le st sep item =
  case item reflexive st of
    POk sp1 st1 x =>
      let 0 le1 = stepLte sp1 in
      case parseMany acc (transitive le1 le) st1 (\leStep, s' =>
             case sep s' of
               POk spS s2 _ =>
                 case item (transitive (stepLte spS) (transitive leStep le1)) s2 of
                   POk spI s3 v => POk (stepAdd spS spI) s3 v
                   PErr s3 sev es => PErr s3 sev es
               PErr s2 sev es => PErr s2 sev es) of
        POk sp2 st2 xs => POk (stepAdd sp1 sp2) st2 (x ::: xs)
        PErr st2 sev es => PErr st2 sev es
    PErr st1 sev es => PErr st1 sev es

export
parseSepBy : {0 bound, rem : Nat} ->
             (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
             (1 st : PState n rem) ->
             ({0 r : Nat} -> (1 _ : PState n r) -> PRes n True r s) ->
             ({0 r : Nat} -> (0 leStep : LTE r rem) -> (1 _ : PState n r) -> PRes n True r a) ->
             PRes n False rem (List a)
parseSepBy acc le st sep item =
  optWith [] st (\s =>
    case parseSepBy1 acc le s sep item of
      POk sp s' xs => POk sp s' (forget xs)
      PErr s' sev es => PErr s' sev es)

------------------------------------------------------------------------------
-- 3-instruction layout & indentation primitives
------------------------------------------------------------------------------

public export
IndentInfo : Type
IndentInfo = Int

public export
initIndent : IndentInfo
initIndent = 0

public export
data ValidIndent
  = AnyIndent
  | AtPos Int
  | AfterPos Int
  | EndOfBlock

public export %inline
isTerminatorTag : TokTag -> Bool
isTerminatorTag t =
     t == TOK_END_INPUT
  || t == TOK_SYM_COMMA
  || t == TOK_SYM_BRACKET_CLOSE
  || t == TOK_SYM_SEMICOLON
  || t == TOK_SYM_BRACE_CLOSE
  || t == TOK_SYM_PAREN_CLOSE
  || t == TOK_SYM_BAR
  || t == TOK_SYM_STAR_STAR
  || t == TOK_KW_IN
  || t == TOK_KW_THEN
  || t == TOK_KW_ELSE
  || t == TOK_KW_WHERE
  || t == TOK_INTERP_END

public export %inline
canContinue : Int -> {n : Nat} -> PRead n -> Nat -> Bool
canContinue indent env pos =
  let t = tapeTag env.tape pos in
  t /= TOK_END_INPUT && t /= TOK_KW_WHERE && tapeStartCol env.tape pos > indent

public export %inline
isAtEnd : Int -> {n : Nat} -> PRead n -> Nat -> Bool
isAtEnd indent env pos =
  isTerminatorTag (tapeTag env.tape pos) || tapeStartCol env.tape pos <= indent

public export %inline
isAtEndIndent : Int -> {n : Nat} -> PRead n -> Nat -> Bool
isAtEndIndent indent env pos =
  tapeTag env.tape pos == TOK_END_INPUT || tapeStartCol env.tape pos <= indent

export %inline
checkEOI : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PCheck n rem
checkEOI env st =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos == TOK_END_INPUT
        then COk st0
        else CErr st0 Recoverable (MkPError (ExpMsg "Expected end of input") (tapeBounds env.tape pos) ::: [])

export %inline
checkContinue : Int -> {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PCheck n rem
checkContinue indent env st =
  case getPos st of
    pos # st0 =>
      if canContinue indent env pos
        then COk st0
        else CErr st0 Recoverable (MkPError ExpUnexpectedEOF (tapeBounds env.tape pos) ::: [])

export
mustContinue : Int -> Maybe String -> {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PCheck n rem
mustContinue indent mreq env st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_END_INPUT then
        CErr st0 Fatal (MkPError (ExpMustContinue mreq) (tapeBounds env.tape pos) ::: [])
      else if t == TOK_KW_WHERE then
        -- Match old `keyword KwWhere; later (fatalError ...)` error location (token after `where`)!
        CErr st0 Fatal (MkPError (ExpMustContinue mreq) (tapeBounds env.tape (S pos)) ::: [])
      else if tapeStartCol env.tape pos <= indent then
        CErr st0 Fatal (MkPError (ExpMustContinue mreq) (tapeBounds env.tape pos) ::: [])
      else
        COk st0

export %inline
checkAtEnd : Int -> {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PCheck n rem
checkAtEnd indent env st =
  case getPos st of
    pos # st0 =>
      if isAtEnd indent env pos
        then COk st0
        else CErr st0 Recoverable (MkPError ExpNotEndOfBlock (tapeBounds env.tape pos) ::: [])

export %inline
checkAtEndIndent : Int -> {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PCheck n rem
checkAtEndIndent indent env st =
  case getPos st of
    pos # st0 =>
      if isAtEndIndent indent env pos
        then COk st0
        else CErr st0 Recoverable (MkPError ExpNotEndOfBlock (tapeBounds env.tape pos) ::: [])

isValidIndent : ValidIndent -> Int -> Bool
isValidIndent AnyIndent    _ = True
isValidIndent (AtPos x)    c = c == x
isValidIndent (AfterPos x) c = c >= x
isValidIndent EndOfBlock   _ = False

afterSemi : ValidIndent -> ValidIndent
afterSemi AnyIndent  = AnyIndent
afterSemi (AtPos c)  = AfterPos c
afterSemi (AfterPos c) = AfterPos c
afterSemi EndOfBlock = EndOfBlock

afterDedent : ValidIndent -> Int -> Int -> ValidIndent
afterDedent AnyIndent    laststart col = if col <= laststart then AnyIndent else EndOfBlock
afterDedent (AfterPos c) laststart col = if col <= laststart then AtPos c   else EndOfBlock
afterDedent (AtPos c)    laststart col = if col <= laststart then AtPos c   else EndOfBlock
afterDedent EndOfBlock   _         _   = EndOfBlock

parseTerminator : ValidIndent -> Int -> {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n False rem ValidIndent
parseTerminator valid laststart env st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_END_INPUT then POk StepSame st0 EndOfBlock
      else if t == TOK_SYM_SEMICOLON then
        case stepToken env st0 of
          POk sp st1 _ => POk (stepWeaken sp) st1 (afterSemi valid)
          PErr st1 sev es => PErr st1 sev es
      else
        POk StepSame st0 (afterDedent valid laststart (tapeStartCol env.tape pos))

parseBlockEntry : ValidIndent -> {n : Nat} -> PRead n ->
                  (1 _ : PState n rem) ->
                  (IndentInfo -> (1 _ : PState n rem) -> PRes n True rem a) ->
                  PRes n True rem (a, ValidIndent)
parseBlockEntry valid env st rule =
  case getPos st of
    pos # st0 =>
      let col = tapeStartCol env.tape pos in
      if not (isValidIndent valid col) then
        let err = case valid of
                    EndOfBlock => ExpMsg "End of block"
                    _          => ExpInvalidIndent
        in failExp err env st0
      else
        case rule col st0 of
          PErr st2 sev es => PErr st2 sev es
          POk sp1 st2 v =>
            case parseTerminator valid col env st2 of
              POk sp2 st3 valid' => POk (stepAdd sp1 sp2) st3 (v, valid')
              PErr st3 sev es => PErr st3 sev es

||| Tail-recursive block entry loop (exact match with `Parser.Rule.Source.blockEntries`).
export
parseBlockEntries : {0 bound, rem : Nat} -> ValidIndent -> {n : Nat} -> PRead n ->
                    (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
                    (1 _ : PState n rem) ->
                    ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> (1 _ : PState n r) -> PRes n True r a) ->
                    PRes n False rem (List a)
parseBlockEntries initValid env acc le st rule = go [<] initValid StepSame (stepAccLe acc le) st
  where
    go : {0 cur : Nat} -> SnocList a -> ValidIndent -> (0 sp : Step False cur rem) ->
         (0 _ : Accessible LT cur) -> (1 _ : PState n cur) -> PRes n False rem (List a)
    go sn valid sp (Access rec) s =
      case getPos s of
        pos # s0 =>
          if tapeTag env.tape pos == TOK_END_INPUT then POk sp s0 (sn <>> [])
          else
            case valid of
              EndOfBlock => POk sp s0 (sn <>> [])
              _ =>
                case saveMark s0 of
                  m # s1 =>
                    case parseBlockEntry valid env s1 (\ind, s' => rule ind (stepLte sp) s') of
                      POk sp1 s2 (v, valid') =>
                        go (sn :< v) valid' (stepAddF sp sp1) (rec _ (stepLt sp1)) (leaveMark m s2)
                      PErr (MkPS p1 i1 Open ast1 ps1 ws1) Recoverable _ =>
                        let sRest = leaveMark m (restoreMark m (MkPS p1 i1 Open ast1 ps1 ws1)) in
                        POk sp sRest (sn <>> [])
                      PErr s2 sev es =>
                        PErr (leaveMark m s2) sev es

export
parseBlock : {0 bound, rem : Nat} -> {n : Nat} -> PRead n ->
             (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
             (1 _ : PState n rem) ->
             ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> (1 _ : PState n r) -> PRes n True r a) ->
             PRes n False rem (List a)
parseBlock env acc le st item =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos == TOK_SYM_BRACE then
        case stepToken env st0 of
          POk sp1 st1 _ =>
            let 0 le1 = stepLte sp1 in
            case parseBlockEntries AnyIndent env acc (transitive le1 le) st1 (\ind, leStep, s' => item ind (transitive leStep le1) s') of
                 POk sp2 st2 ps =>
                   case expectSym SymBraceClose env st2 of
                     POk sp3 st3 () =>
                       POk (stepWeaken (stepAdd (stepAdd sp1 sp2) sp3)) st3 ps
                     PErr st3 sev es => PErr st3 sev es
                 PErr st2 sev es => PErr st2 sev es
          PErr st1 sev es => PErr st1 sev es
      else
        let col = tapeStartCol env.tape pos in
        parseBlockEntries (AtPos col) env acc le st0 item

export
parseBlockAfter : {0 bound, rem : Nat} -> Int -> {n : Nat} -> PRead n ->
                  (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
                  (1 _ : PState n rem) ->
                  ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> (1 _ : PState n r) -> PRes n True r a) ->
                  PRes n False rem (List a)
parseBlockAfter mincol env acc le st item =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos == TOK_SYM_BRACE then
        parseBlock env acc le st0 item
      else
        let col = tapeStartCol env.tape pos in
        if col <= mincol then POk StepSame st0 []
        else parseBlockEntries (AtPos col) env acc le st0 item

export
parseNonEmptyBlock : {0 bound, rem : Nat} -> {n : Nat} -> PRead n ->
                     (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
                     (1 _ : PState n rem) ->
                     ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> (1 _ : PState n r) -> PRes n True r a) ->
                     PRes n True rem (List1 a)
parseNonEmptyBlock env acc le st item =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos == TOK_SYM_BRACE then
        case stepToken env st0 of
          POk sp1 st1 _ =>
            let 0 le1 = stepLte sp1 in
            case parseBlockEntry AnyIndent env st1 (\ind, s' => item ind le1 s') of
                 POk sp2 st2 (x, v') =>
                   let 0 sp12 = stepAdd sp1 sp2
                       0 le12 = stepLte sp12
                   in case parseBlockEntries v' env acc (transitive le12 le) st2 (\ind, leStep, s' => item ind (transitive leStep le12) s') of
                        POk sp3 st3 xs =>
                          case expectSym SymBraceClose env st3 of
                            POk sp4 st4 () =>
                              POk (stepAdd (stepAdd sp12 sp3) sp4) st4 (x ::: xs)
                            PErr st4 sev es => PErr st4 sev es
                        PErr st3 sev es => PErr st3 sev es
                 PErr st2 sev es => PErr st2 sev es
          PErr st1 sev es => PErr st1 sev es
      else
        let col = tapeStartCol env.tape pos in
        case parseBlockEntry (AtPos col) env st0 (\ind, s' => item ind reflexive s') of
          POk sp1 st1 (x, v') =>
            let 0 le1 = stepLte sp1 in
            case parseBlockEntries v' env acc (transitive le1 le) st1 (\ind, leStep, s' => item ind (transitive leStep le1) s') of
              POk sp2 st2 xs => POk (stepAdd sp1 sp2) st2 (x ::: xs)
              PErr st2 sev es => PErr st2 sev es
          PErr st1 sev es => PErr st1 sev es

export
parseNonEmptyBlockAfter : {0 bound, rem : Nat} -> Int -> {n : Nat} -> PRead n ->
                          (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
                          (1 _ : PState n rem) ->
                          ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> (1 _ : PState n r) -> PRes n True r a) ->
                          PRes n True rem (List1 a)
parseNonEmptyBlockAfter mincol env acc le st item =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos == TOK_SYM_BRACE then
        parseNonEmptyBlock env acc le st0 item
      else
        let col = tapeStartCol env.tape pos in
        if col <= mincol then fatalExp (ExpMsg "Expected an indented non-empty block") env st0
        else
          case parseBlockEntry (AtPos col) env st0 (\ind, s' => item ind reflexive s') of
            POk sp1 st1 (x, v') =>
              let 0 le1 = stepLte sp1 in
              case parseBlockEntries v' env acc (transitive le1 le) st1 (\ind, leStep, s' => item ind (transitive leStep le1) s') of
                POk sp2 st2 xs => POk (stepAdd sp1 sp2) st2 (x ::: xs)
                PErr st2 sev es => PErr st2 sev es
            PErr st1 sev es => PErr st1 sev es

export
parseBlockWithOptHeaderAfter :
    {0 bound, rem : Nat} -> Int -> {n : Nat} -> PRead n ->
    (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
    (1 _ : PState n rem) ->
    ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> (1 _ : PState n r) -> PRes n True r hd) ->
    ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> (1 _ : PState n r) -> PRes n True r a) ->
    PRes n False rem (Maybe hd, List a)
parseBlockWithOptHeaderAfter mincol env acc le st header item =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos == TOK_SYM_BRACE then
        case stepToken env st0 of
          POk sp1 st1 _ =>
            let 0 le1 = stepLte sp1 in
            case optMaybe st1 (\s => parseBlockEntry AnyIndent env s (\ind, s' => header ind le1 s')) of
                 POk sp2 st2 mhd =>
                   let 0 sp12 = stepAdd sp1 sp2
                       0 le12 = stepLte sp12
                       nextV = maybe AnyIndent snd mhd
                   in case parseBlockEntries nextV env acc (transitive le12 le) st2 (\ind, leStep, s' => item ind (transitive leStep le12) s') of
                        POk sp3 st3 ps =>
                          case expectSym SymBraceClose env st3 of
                            POk sp4 st4 () =>
                              POk (stepWeaken (stepAdd (stepAdd sp12 sp3) sp4)) st4 (map fst mhd, ps)
                            PErr st4 sev es => PErr st4 sev es
                        PErr st3 sev es => PErr st3 sev es
                 PErr st2 sev es => PErr st2 sev es
          PErr st1 sev es => PErr st1 sev es
      else
        let col = tapeStartCol env.tape pos in
        if col <= mincol then POk StepSame st0 (Nothing, [])
        else
          case optMaybe st0 (\s => parseBlockEntry (AtPos col) env s (\ind, s' => header ind reflexive s')) of
            POk sp1 st1 mhd =>
              let 0 le1 = stepLte sp1 in
              case parseBlockEntries (AtPos col) env acc (transitive le1 le) st1 (\ind, leStep, s' => item ind (transitive leStep le1) s') of
                POk sp2 st2 ps => POk (stepAdd sp1 sp2) st2 (map fst mhd, ps)
                PErr st2 sev es => PErr st2 sev es
            PErr st1 sev es => PErr st1 sev es

------------------------------------------------------------------------------
-- Top-level cursor runner (freezes linear AstBuilder, pragmas, and warnings once)
------------------------------------------------------------------------------

vecToList : {m : Nat} -> Vector m a -> List a
vecToList {m} v = go m reflexive []
  where
    go : (k : Nat) -> (0 _ : LTE k m) -> List a -> List a
    go Z _ acc = acc
    go (S k) fits acc = go k (lteSuccLeft fits) (index1 v (natToFinLT k {prf = fits}) :: acc)

finishPS : OriginDesc -> (1 _ : PState n rem) -> !* (ParsingWarnings, List PragmaUse, ParseTree)
finishPS orig (MkPS _ _ _ ast ps ws) =
  case freezeAst orig ast of
    MkBang tree => case Linear.Vec.size ps of
      Val _ # ps' => case Linear.Vec.freeze ps' of
        MkBang pV => case Linear.Vec.size ws of
          Val _ # ws' => case Linear.Vec.freeze ws' of
            MkBang wV => MkBang (vecToList wV, vecToList pV, tree)

dropPS : (1 _ : PState n rem) -> !* ()
dropPS (MkPS _ _ _ ast ps ws) =
  case dropAstBuilder ast of
    MkBang () => case Linear.Vec.freeze ps of
      MkBang _ => case Linear.Vec.freeze ws of
        MkBang _ => MkBang ()

||| Run a direct-style cursor parser over an interned `TokenTape n`, freezing
||| its `ParseTree`, pragma uses, and warnings on success, or rendering its
||| `PError`s only on failure.
export
runCursor : {n : Nat} -> {0 c : Bool} -> TokenTape n -> OriginDesc ->
            ((env : PRead n) -> (0 acc : Accessible LT n) -> (1 st : PState n n) -> PRes n c n a) ->
            Either (List1 ParsingError) (ParsingWarnings, List PragmaUse, ParseTree, a)
runCursor {n} tape orig entry =
  let env = MkPRead tape orig
      MkBang out =
        withAstBuilder (max 32 n) (\ast =>
        withCapacity 8 (MkPragmaUse KwDefault EmptyFC) (\ps =>
        withCapacity 4 (Nothing, TrailingLambda) (\ws =>
          case entry env (wellFounded n) (MkPS 0 Refl Open ast ps ws) of
            POk _ st' val =>
              case finishPS orig st' of
                MkBang (warns, prags, tree) => MkBang (Right (warns, prags, tree, val))
            PErr st' _ errs =>
              case dropPS st' of
                MkBang () => MkBang (Left (map renderPError errs)))))
  in out
