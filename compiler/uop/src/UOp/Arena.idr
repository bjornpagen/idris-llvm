-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat arena representation mirroring the C++ backend 1-for-1, typed scoped
||| hash-consing builder, total lowering from intrinsically typed IR, full
||| structural/type verifier, and post-memory Perceus linear ownership checker.
module UOp.Arena

import Data.Bits
import Data.List
import Data.Vect
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

public export
UOpId : Type
UOpId = Nat

public export
RegionId : Type
RegionId = Nat

||| Typed payload attached to a flat arena UOp node.
public export
data ArgPayload : Type where
  ArgNone        : ArgPayload
  ArgConst       : ConstVal -> ArgPayload
  ArgParamSlot   : Nat -> OwnershipMode -> ArgPayload
  ArgAlu         : AluOp -> ArgPayload
  ArgCast        : CastOp -> ArgPayload
  ArgGuard       : GuardKind -> CrashCause -> Loc -> ArgPayload
  ArgCrash       : CrashCause -> Loc -> ArgPayload
  ArgUnreachable : (trusted : Bool) -> ArgPayload
  ArgCall        : Nat -> String -> ArgPayload
  ArgExtSym      : Nat -> String -> ArgPayload
  ArgRegion      : RegionId -> ArgPayload
  ArgJump        : RegionId -> ArgPayload
  ArgSwitch      : List (Integer, RegionId) -> RegionId -> ArgPayload
  ArgWait        : RegionId -> RegionId -> ArgPayload
  ArgCon         : (sumId : Nat) -> (ctorId : Nat) -> (holeMask : Bits64) -> ArgPayload
  ArgField       : (sumId : Nat) -> (ctorId : Nat) -> (fieldIdx : Nat) -> ArgPayload
  ArgLambda      : Nat -> RegionId -> ArgPayload
  ArgMemoDelay   : Bool -> RegionId -> ArgPayload
  ArgMemoForce   : MemoMode -> Loc -> ArgPayload
  ArgArrayBuild  : Nat -> RegionId -> ArgPayload
  ArgArrayView   : Nat -> ArgPayload
  ArgRange       : AxisKind -> RegionId -> ArgPayload
  ArgReduce      : AcOp -> RegionId -> ArgPayload
  ArgAlloc       : AllocKind -> ArgPayload
  ArgLoad        : LoadMode -> ArgPayload
  ArgStore       : StoreMode -> ArgPayload
  ArgArrayUpdate : RegionId -> ArgPayload
  ArgDrop        : DropKind -> ArgPayload
  ArgReuse       : Nat -> Nat -> Bits64 -> ArgPayload
  ArgHole        : HoleKind -> ArgPayload
  ArgFrame       : FrameKind -> Nat -> ArgPayload

public export
eqArgPayload : ArgPayload -> ArgPayload -> Bool
eqArgPayload ArgNone ArgNone = True
eqArgPayload (ArgConst a) (ArgConst b) = a == b
eqArgPayload (ArgParamSlot i1 m1) (ArgParamSlot i2 m2) = i1 == i2 && m1 == m2
eqArgPayload (ArgAlu a) (ArgAlu b) = a == b
eqArgPayload (ArgCast a) (ArgCast b) = a == b
eqArgPayload (ArgGuard g1 c1 l1) (ArgGuard g2 c2 l2) = g1 == g2 && c1 == c2 && l1 == l2
eqArgPayload (ArgCrash c1 l1) (ArgCrash c2 l2) = c1 == c2 && l1 == l2
eqArgPayload (ArgUnreachable a) (ArgUnreachable b) = a == b
eqArgPayload (ArgCall i1 n1) (ArgCall i2 n2) = i1 == i2 && n1 == n2
eqArgPayload (ArgExtSym i1 n1) (ArgExtSym i2 n2) = i1 == i2 && n1 == n2
eqArgPayload (ArgRegion a) (ArgRegion b) = a == b
eqArgPayload (ArgJump a) (ArgJump b) = a == b
eqArgPayload (ArgSwitch a1 d1) (ArgSwitch a2 d2) = a1 == a2 && d1 == d2
eqArgPayload (ArgWait r1 c1) (ArgWait r2 c2) = r1 == r2 && c1 == c2
eqArgPayload (ArgCon s1 c1 m1) (ArgCon s2 c2 m2) = s1 == s2 && c1 == c2 && m1 == m2
eqArgPayload (ArgField s1 c1 f1) (ArgField s2 c2 f2) = s1 == s2 && c1 == c2 && f1 == f2
eqArgPayload (ArgLambda c1 r1) (ArgLambda c2 r2) = c1 == c2 && r1 == r2
eqArgPayload (ArgMemoDelay f1 r1) (ArgMemoDelay f2 r2) = f1 == f2 && r1 == r2
eqArgPayload (ArgMemoForce a l1) (ArgMemoForce b l2) = a == b && l1 == l2
eqArgPayload (ArgArrayBuild k1 r1) (ArgArrayBuild k2 r2) = k1 == k2 && r1 == r2
eqArgPayload (ArgArrayView a) (ArgArrayView b) = a == b
eqArgPayload (ArgRange a1 r1) (ArgRange a2 r2) = a1 == a2 && r1 == r2
eqArgPayload (ArgReduce a1 r1) (ArgReduce a2 r2) = a1 == a2 && r1 == r2
eqArgPayload (ArgAlloc a) (ArgAlloc b) = a == b
eqArgPayload (ArgLoad a) (ArgLoad b) = a == b
eqArgPayload (ArgStore a) (ArgStore b) = a == b
eqArgPayload (ArgArrayUpdate a) (ArgArrayUpdate b) = a == b
eqArgPayload (ArgDrop a) (ArgDrop b) = a == b
eqArgPayload (ArgReuse s1 c1 m1) (ArgReuse s2 c2 m2) = s1 == s2 && c1 == c2 && m1 == m2
eqArgPayload (ArgHole a) (ArgHole b) = a == b
eqArgPayload (ArgFrame k1 n1) (ArgFrame k2 n2) = k1 == k2 && n1 == n2
eqArgPayload _ _ = False

public export
Eq ArgPayload where
  (==) = eqArgPayload

||| Flat UOp node matching `UOp(op, subop, flags, ty, home, src[], arg)`.
public export
record UOpNode where
  constructor MkUOpNode
  nodeId : UOpId
  op     : Op
  flags  : Bits16
  ty     : Ty
  home   : RegionId
  src    : List UOpId
  arg    : ArgPayload

public export
Eq UOpNode where
  a == b = a.nodeId == b.nodeId
        && a.op     == b.op
        && a.flags  == b.flags
        && a.ty     == b.ty
        && a.home   == b.home
        && a.src    == b.src
        && a.arg    == b.arg

||| Flat Region node matching `Region(parent, kind, params[], stmts[], term)`.
public export
record RegionNode where
  constructor MkRegionNode
  rgnId  : RegionId
  parent : Maybe RegionId
  kind   : RegionKind
  params : List UOpId
  stmts  : List UOpId
  term   : UOpId

public export
Eq RegionNode where
  a == b = a.rgnId  == b.rgnId
        && a.parent == b.parent
        && a.kind   == b.kind
        && a.params == b.params
        && a.stmts  == b.stmts
        && a.term   == b.term

||| Complete function graph in flat arena form.
public export
record FnGraph where
  constructor MkFnGraph
  fnName  : String
  params  : List (Ty, OwnershipMode)
  retTy   : Ty
  root    : RegionId
  nodes   : List UOpNode
  regions : List RegionNode

public export
Eq FnGraph where
  a == b = a.fnName  == b.fnName
        && a.params  == b.params
        && a.retTy   == b.retTy
        && a.root    == b.root
        && a.nodes   == b.nodes
        && a.regions == b.regions

-- Typed scoped hash-consing table (zero String keys, exact IEEE-754 float bits)

public export
data PureKey : Type where
  PKConst      : ConstVal -> PureKey
  PKAlu        : AluOp -> Ty -> List UOpId -> PureKey
  PKCast       : CastOp -> Ty -> UOpId -> PureKey
  PKWhere      : Ty -> UOpId -> UOpId -> UOpId -> PureKey
  PKField      : Nat -> Nat -> Nat -> Ty -> UOpId -> PureKey
  PKTag        : UOpId -> PureKey
  PKArrayIndex : Ty -> UOpId -> List UOpId -> PureKey
  PKArrayView  : Nat -> Ty -> List UOpId -> PureKey
  PKExtPure    : Nat -> Ty -> List UOpId -> PureKey

public export
Eq PureKey where
  PKConst a == PKConst b = a == b
  PKAlu o1 t1 s1 == PKAlu o2 t2 s2 = o1 == o2 && t1 == t2 && s1 == s2
  PKCast c1 t1 u1 == PKCast c2 t2 u2 = c1 == c2 && t1 == t2 && u1 == u2
  PKWhere t1 c1 a1 b1 == PKWhere t2 c2 a2 b2 = t1 == t2 && c1 == c2 && a1 == a2 && b1 == b2
  PKField s1 c1 f1 t1 u1 == PKField s2 c2 f2 t2 u2 = s1 == s2 && c1 == c2 && f1 == f2 && t1 == t2 && u1 == u2
  PKTag u1 == PKTag u2 = u1 == u2
  PKArrayIndex t1 a1 i1 == PKArrayIndex t2 a2 i2 = t1 == t2 && a1 == a2 && i1 == i2
  PKArrayView r1 t1 s1 == PKArrayView r2 t2 s2 = r1 == r2 && t1 == t2 && s1 == s2
  PKExtPure i1 t1 s1 == PKExtPure i2 t2 s2 = i1 == i2 && t1 == t2 && s1 == s2
  _ == _ = False

public export
record ParamKey where
  constructor MkParamKey
  ownerRegion : RegionId
  slotIndex   : Nat

public export
Eq ParamKey where
  a == b = a.ownerRegion == b.ownerRegion && a.slotIndex == b.slotIndex

public export
ScopedTable : Type
ScopedTable = List (List (PureKey, UOpId))

public export
lookupScope : PureKey -> ScopedTable -> Maybe UOpId
lookupScope _ [] = Nothing
lookupScope k (layer :: rest) =
  case lookup k layer of
    Just u  => Just u
    Nothing => lookupScope k rest

public export
insertScope : PureKey -> UOpId -> ScopedTable -> ScopedTable
insertScope k u [] = [[(k, u)]]
insertScope k u (layer :: rest) = ((k, u) :: layer) :: rest

public export
isHeapReadKey : PureKey -> Bool
isHeapReadKey (PKField _ _ _ _ _)  = True
isHeapReadKey (PKTag _)            = True
isHeapReadKey (PKArrayIndex _ _ _) = True
isHeapReadKey _                    = False

public export
evictLayer : List (PureKey, UOpId) -> List (PureKey, UOpId)
evictLayer [] = []
evictLayer ((k, u) :: rest) =
  if isHeapReadKey k then evictLayer rest else (k, u) :: evictLayer rest

||| Evict heap-reading keys (`FIELD`, `TAG`, `ARRAY_INDEX`) from all active
||| scope layers on any cell-destroying or memory-mutating statement so stale
||| pre-reuse/pre-drop reads can NEVER alias with post-reuse values.
public export
evictHeapReads : ScopedTable -> ScopedTable
evictHeapReads []              = []
evictHeapReads (layer :: rest) = evictLayer layer :: evictHeapReads rest

public export
pushScope : ScopedTable -> ScopedTable
pushScope st = [] :: st

public export
popScope : ScopedTable -> ScopedTable
popScope [] = []
popScope (_ :: rest) = rest

-- Total Arena Lowering Builder

public export
record BuildState where
  constructor MkBuildState
  nextNode : UOpId
  nextRgn  : RegionId
  nodesRev : List UOpNode
  rgnsRev  : List RegionNode
  scopes   : ScopedTable

public export
initBuild : BuildState
initBuild = MkBuildState 0 0 [] [] [[]]

public export
setScopes : ScopedTable -> BuildState -> BuildState
setScopes sc (MkBuildState nn nr ns rs _) = MkBuildState nn nr ns rs sc

public export
enterRegionState : BuildState -> BuildState
enterRegionState (MkBuildState nn nr ns rs sc) = MkBuildState nn (S nr) ns rs (pushScope sc)

public export
finishRegionState : RegionNode -> BuildState -> BuildState
finishRegionState rn (MkBuildState nn nr ns rs sc) = MkBuildState nn nr ns (rn :: rs) (popScope sc)

public export
allocNode : Op -> Bits16 -> Ty -> RegionId -> List UOpId -> ArgPayload -> BuildState -> (UOpId, BuildState)
allocNode o fl t r ss a (MkBuildState nn nr ns rs sc) =
  (nn, MkBuildState (S nn) nr (MkUOpNode nn o fl t r ss a :: ns) rs sc)

||| Returns `(uid, wasFresh, st')` so freshly allocated heap-reading pure nodes
||| (`FIELD`, `TAG`, `ARRAY_INDEX`) can be anchored in `stmts` before any
||| subsequent `RESET`/`DROP`/`REUSE` destroys their source cell.
public export
emitConsed : PureKey -> Op -> Ty -> RegionId -> List UOpId -> ArgPayload -> BuildState -> (UOpId, Bool, BuildState)
emitConsed key o t r ss a st =
  case lookupScope key st.scopes of
    Just existing => (existing, False, st)
    Nothing =>
      let (uid, st1) = allocNode o 0 t r ss a st
      in (uid, True, setScopes (insertScope key uid st1.scopes) st1)

public export
lowerPure : RegionId -> Env ctx UOpId -> PureExpr tenv ctx t -> BuildState -> (UOpId, Bool, BuildState)
lowerPure r _ (EConst c) st =
  emitConsed (PKConst c) OpConst (constTy c) r [] (ArgConst c) st
lowerPure r env (EAluUnary op v resTy) st =
  let u = lookupVar env v
  in emitConsed (PKAlu op resTy [u]) OpAlu resTy r [u] (ArgAlu op) st
lowerPure r env (EAluBin op v1 v2 resTy) st =
  let u1 = lookupVar env v1
      u2 = lookupVar env v2
  in emitConsed (PKAlu op resTy [u1, u2]) OpAlu resTy r [u1, u2] (ArgAlu op) st
lowerPure r env (EAluDiv op a v1 (MkWitness v2)) st =
  let u1 = lookupVar env v1
      u2 = lookupVar env v2
  in emitConsed (PKAlu op a [u1, u2]) OpAlu a r [u1, u2] (ArgAlu op) st
lowerPure r env (ECast cop v resTy) st =
  let u = lookupVar env v
  in emitConsed (PKCast cop resTy u) OpCast resTy r [u] (ArgCast cop) st
lowerPure r env (EWhere a vc vt vf) st =
  let c = lookupVar env vc
      t = lookupVar env vt
      f = lookupVar env vf
  in emitConsed (PKWhere a c t f) OpWhere a r [c, t, f] ArgNone st
lowerPure r env (EFieldVal sid cid fidx fty v) st =
  let u = lookupVar env v
  in emitConsed (PKField sid cid fidx fty u) OpField fty r [u] (ArgField sid cid fidx) st
lowerPure r env (ETag v) st =
  let u = lookupVar env v
  in emitConsed (PKTag u) OpTag (TInt W32 Unsigned) r [u] ArgNone st
lowerPure r env (EArrayIndex a arr idxs) st =
  let ua = lookupVar env arr
      us = lookupVectVars env idxs
  in emitConsed (PKArrayIndex a ua us) OpArrayIndex a r (ua :: us) ArgNone st
lowerPure r env (EArrayView a arr outRank off exts strs) st =
  let ua = lookupVar env arr
      uo = lookupVar env off
      ue = lookupVectVars env exts
      us = lookupVectVars env strs
      allSrc = ua :: uo :: (ue ++ us)
  in emitConsed (PKArrayView outRank (TArray outRank a) allSrc)
       OpArrayView (TArray outRank a) r allSrc (ArgArrayView outRank) st
lowerPure r env (EExtPure sym args) st =
  let us = lookupAllVars env args
  in emitConsed (PKExtPure sym.symId sym.ret us)
       OpExtCall sym.ret r us (ArgExtSym sym.symId sym.name) st

public export
pureReadsHeap : PureExpr tenv ctx t -> Bool
pureReadsHeap (EFieldVal _ _ _ _ _) = True
pureReadsHeap (ETag _)              = True
pureReadsHeap (EArrayIndex _ _ _)   = True
pureReadsHeap _                     = False

public export
barrierScopes : BuildState -> BuildState
barrierScopes st = setScopes (evictHeapReads st.scopes) st

public export
allocParamsEnv : RegionId -> Nat -> (ps : List (Ty, OwnershipMode)) -> BuildState ->
                 (List UOpId, Env (map Builtin.fst ps) UOpId, BuildState)
allocParamsEnv _ _ [] st = ([], ENil, st)
allocParamsEnv r idx ((t, m) :: rest) st =
  let (u, st1) = allocNode OpParam 0 t r [] (ArgParamSlot idx m) st
      (us, envRest, st2) = allocParamsEnv r (S idx) rest st1
  in (u :: us, ECons u envRest, st2)

public export
allocOwnedParamsEnv : RegionId -> Nat -> (ts : List Ty) -> BuildState ->
                      (List UOpId, Env ts UOpId, BuildState)
allocOwnedParamsEnv _ _ [] st = ([], ENil, st)
allocOwnedParamsEnv r idx (t :: ts) st =
  let (u, st1) = allocNode OpParam 0 t r [] (ArgParamSlot idx Owned) st
      (us, envRest, st2) = allocOwnedParamsEnv r (S idx) ts st1
  in (u :: us, ECons u envRest, st2)

public export
allocRankIdxParams : RegionId -> Nat -> (k : Nat) -> BuildState ->
                     (List UOpId, Env (repeatTy k (TInt W64 Signed)) UOpId, BuildState)
allocRankIdxParams _ _ Z st = ([], ENil, st)
allocRankIdxParams r idx (S k) st =
  let (u, st1) = allocNode OpParam 0 (TInt W64 Signed) r [] (ArgParamSlot idx Borrow) st
      (us, envRest, st2) = allocRankIdxParams r (S idx) k st1
  in (u :: us, ECons u envRest, st2)

public export
bufTargetSrcs : Env ctx UOpId -> BufTarget ctx a -> List UOpId
bufTargetSrcs env (BufLArray b i)  = [lookupVar env b, lookupVar env i]
bufTargetSrcs env (BufIOArray b i) = [lookupVar env b, lookupVar env i]
bufTargetSrcs env (BufIORef r)     = [lookupVar env r]
bufTargetSrcs env (BufBytes b i)   = [lookupVar env b, lookupVar env i]

mutual
  public export
  lowerRegionBody : RegionId -> Env joins RegionId -> Env loops RegionId -> Env ctx UOpId ->
                    List UOpId -> Region tenv sigs ph joins loops ctx retT ->
                    BuildState -> (List UOpId, UOpId, BuildState)
  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SPure e k) st =
    let (u, fresh, st1) = lowerPure r vEnv e st
        stmtsRev' = if fresh && pureReadsHeap e then u :: stmtsRev else stmtsRev
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) stmtsRev' k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SGuard g cause loc t _ v extras k) st =
    let uv = lookupVar vEnv v
        ue = lookupAllVars vEnv extras
        (u, st1) = allocNode OpGuard 0 t r (uv :: ue) (ArgGuard g cause loc) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) (k (MkWitness Here)) st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SJoin jParams jBody cont) st =
    let (jr, st1) = buildSubRegionSpecs (Just r) RgnJoin jEnv lEnv vEnv jParams jBody st
        (u, st2) = allocNode OpJoin 0 TUnit r [] (ArgRegion jr) st1
    in lowerRegionBody r (ECons jr jEnv) lEnv vEnv (u :: stmtsRev) cont st2

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SLoop lParams inits body) st =
    let lr = st.nextRgn
        st0 = enterRegionState st
        (pIds, pEnv, st1) = allocParamsEnv lr 0 lParams st0
        (bStmts, bTerm, st2) = lowerRegionBody lr jEnv (ECons lr lEnv) (appendEnv pEnv vEnv) [] body st1
        rNode = MkRegionNode lr (Just r) RgnLoop pIds bStmts bTerm
        st3 = finishRegionState rNode st2
        initIds = lookupAllVars vEnv inits
        (u, st4) = allocNode OpLoop 0 TUnit r initIds (ArgRegion lr) st3
        (termId, st5) = allocNode OpJump 0 TUnit r initIds (ArgJump lr) st4
    in (reverse (u :: stmtsRev), termId, st5)

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SCall fv fnName resTy args k) st =
    let us = lookupAllVars vEnv args
        (u, st1) = allocNode OpCall 0 resTy r us (ArgCall (fnVarIdx fv) fnName) (barrierScopes st)
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SExtCall sym args k) st =
    let us = lookupAllVars vEnv args
        stIn = if sym.mem == MemWrite || sym.flags.writesRc then barrierScopes st else st
        (u, st1) = allocNode OpExtCall 0 sym.ret r us (ArgExtSym sym.symId sym.name) stIn
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SCon sid cid _ finits k) st =
    let us = lookupFieldInits vEnv finits
        hmask = holeMaskOf 0 finits
        (u, st1) = allocNode OpCon 0 (TSum sid) r us (ArgCon sid cid hmask) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SHoleRoot hty k) st =
    let (u, st1) = allocNode OpHole 0 (THolePtr hty) r [] (ArgHole HoleRoot) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SHoleField _ _ fidx hty cell k) st =
    let uc = lookupVar vEnv cell
        (u, st1) = allocNode OpHole 0 (THolePtr hty) r [uc] (ArgHole (HoleField fidx)) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SHoleFill hp val k) st =
    let uh = lookupVar vEnv hp
        uv = lookupVar vEnv val
        (u, st1) = allocNode OpHole 0 TUnit r [uh, uv] (ArgHole HoleFill) (barrierScopes st)
    in lowerRegionBody r jEnv lEnv vEnv (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SHoleTake a hp k) st =
    let uh = lookupVar vEnv hp
        (u, st1) = allocNode OpHole 0 a r [uh] (ArgHole HoleTake) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SLambda cid capTys argTys _ caps body k) st =
    let capIds = lookupAllVars vEnv caps
        lamR = st.nextRgn
        st0 = enterRegionState st
        (pIds, pEnv, st1) = allocOwnedParamsEnv lamR 0 (argTys ++ capTys) st0
        (bStmts, bTerm, st2) = lowerRegionBody lamR ENil ENil pEnv [] body st1
        rNode = MkRegionNode lamR (Just r) RgnLambda pIds bStmts bTerm
        st3 = finishRegionState rNode st2
        (u, st4) = allocNode OpLambda 0 (TClosure cid) r capIds (ArgLambda cid lamR) st3
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st4

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SApply clos _ resTy args k) st =
    let uc = lookupVar vEnv clos
        us = lookupAllVars vEnv args
        (u, st1) = allocNode OpApply 0 resTy r (uc :: us) ArgNone (barrierScopes st)
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SMemoDelay resTy isCaf capTys caps body k) st =
    let capIds = lookupAllVars vEnv caps
        memoR = st.nextRgn
        st0 = enterRegionState st
        (pIds, pEnv, st1) = allocOwnedParamsEnv memoR 0 capTys st0
        (bStmts, bTerm, st2) = lowerRegionBody memoR ENil ENil pEnv [] body st1
        rNode = MkRegionNode memoR (Just r) RgnMemo pIds bStmts bTerm
        st3 = finishRegionState rNode st2
        (u, st4) = allocNode OpMemoDelay 0 (TMemo resTy) r capIds (ArgMemoDelay isCaf memoR) st3
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st4

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SMemoForce mode a thunk k) st =
    let ut = lookupVar vEnv thunk
        (u, st1) = allocNode OpMemoForce 0 a r [ut] (ArgMemoForce mode (MkLoc "" 0 0)) (barrierScopes st)
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SArrayBuild rank elemTy exts body k) st =
    let ue = lookupVectVars vEnv exts
        bR = st.nextRgn
        st0 = enterRegionState st
        (pIds, pEnv, st1) = allocRankIdxParams bR 0 rank st0
        (bStmts, bTerm, st2) = lowerRegionBody bR ENil ENil (appendEnv pEnv vEnv) [] body st1
        rNode = MkRegionNode bR (Just r) RgnArrayBody pIds bStmts bTerm
        st3 = finishRegionState rNode st2
        (u, st4) = allocNode OpArrayBuild 0 (TArray rank elemTy) r ue (ArgArrayBuild rank bR) st3
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st4

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SRange axis ext body k) st =
    let ue = lookupVar vEnv ext
        (bR, st1) = buildSubRegionSpecs (Just r) RgnRangeBody ENil ENil vEnv [(TInt W64 Signed, Borrow)] body st
        (u, st2) = allocNode OpRange 0 TUnit r [ue] (ArgRange axis bR) st1
    in lowerRegionBody r jEnv lEnv vEnv (u :: stmtsRev) k st2

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SReduce acOp a ext initV body k) st =
    let ue = lookupVar vEnv ext
        ui = lookupVar vEnv initV
        (bR, st1) = buildSubRegionSpecs (Just r) RgnReduceBody ENil ENil vEnv [(TInt W64 Signed, Borrow)] body st
        (u, st2) = allocNode OpReduce 0 a r [ue, ui] (ArgReduce acOp bR) st1
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st2

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SBarrier k) st =
    let (u, st1) = allocNode OpBarrier 0 TUnit r [] ArgNone st
    in lowerRegionBody r jEnv lEnv vEnv (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SAlloc kind cnt resTy k) st =
    let uc = lookupVar vEnv cnt
        (u, st1) = allocNode OpAlloc 0 resTy r [uc] (ArgAlloc kind) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SLoad mode elemTy target k) st =
    let srcs = bufTargetSrcs vEnv target
        (u, st1) = allocNode OpLoad 0 elemTy r srcs (ArgLoad mode) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SStore mode target val k) st =
    let srcs = bufTargetSrcs vEnv target ++ [lookupVar vEnv val]
        (u, st1) = allocNode OpStore 0 TUnit r srcs (ArgStore mode) (barrierScopes st)
    in lowerRegionBody r jEnv lEnv vEnv (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SExchange a buf idx val k) st =
    let ub = lookupVar vEnv buf
        ui = lookupVar vEnv idx
        uv = lookupVar vEnv val
        (u, st1) = allocNode OpExchange 0 a r [ub, ui, uv] ArgNone (barrierScopes st)
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SSwap buf i j k) st =
    let ub = lookupVar vEnv buf
        ui = lookupVar vEnv i
        uj = lookupVar vEnv j
        (u, st1) = allocNode OpSwap 0 TUnit r [ub, ui, uj] ArgNone (barrierScopes st)
    in lowerRegionBody r jEnv lEnv vEnv (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SArrayUpdate a buf idx upd k) st =
    let ub = lookupVar vEnv buf
        ui = lookupVar vEnv idx
        uR = st.nextRgn
        st0 = enterRegionState st
        (pIds, pEnv, st1) = allocOwnedParamsEnv uR 0 [a] st0
        (bStmts, bTerm, st2) = lowerRegionBody uR ENil ENil pEnv [] upd st1
        rNode = MkRegionNode uR (Just r) RgnUpdateBody pIds bStmts bTerm
        st3 = finishRegionState rNode st2
        (u, st4) = allocNode OpArrayUpdate 0 TUnit r [ub, ui] (ArgArrayUpdate uR) (barrierScopes st3)
    in lowerRegionBody r jEnv lEnv vEnv (u :: stmtsRev) k st4

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SStrConcat _ pieces k) st =
    let us = lookupAllVars vEnv pieces
        (u, st1) = allocNode OpStrConcat 0 TStr r us ArgNone st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SStrWrite b _ pieces k) st =
    let ub = lookupVar vEnv b
        us = lookupAllVars vEnv pieces
        (u, st1) = allocNode OpStrWrite 0 TBuilder r (ub :: us) ArgNone st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SDup v k) st =
    let uv = lookupVar vEnv v
        (u, st1) = allocNode OpDup 0 TUnit r [uv] ArgNone st
    in lowerRegionBody r jEnv lEnv vEnv (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SDrop dk v k) st =
    let uv = lookupVar vEnv v
        (u, st1) = allocNode OpDrop 0 TUnit r [uv] (ArgDrop dk) (barrierScopes st)
    in lowerRegionBody r jEnv lEnv vEnv (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SIsUnique v k) st =
    let uv = lookupVar vEnv v
        (u, st1) = allocNode OpIsUnique 0 TBool r [uv] ArgNone st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SReset cell k) st =
    let uc = lookupVar vEnv cell
        (u, st1) = allocNode OpReset 0 TReuseTok r [uc] ArgNone (barrierScopes st)
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SReuse tok sid cid mask _ fields k) st =
    let ut = lookupVar vEnv tok
        us = lookupAllVars vEnv fields
        (u, st1) = allocNode OpReuse 0 (TSum sid) r (ut :: us) (ArgReuse sid cid mask) (barrierScopes st)
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SFrameOp fk bytesOrOff _ resTy args k) st =
    let us = lookupAllVars vEnv args
        (u, st1) = allocNode OpFrameOp 0 resTy r us (ArgFrame fk bytesOrOff) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  -- Terminators
  lowerRegionBody r _ _ vEnv stmtsRev (TReturn v) st =
    let uv = lookupVar vEnv v
        (u, st1) = allocNode OpReturn 0 TUnit r [uv] ArgNone st
    in (reverse stmtsRev, u, st1)

  lowerRegionBody r jEnv _ vEnv stmtsRev (TJumpJoin jv args) st =
    let jr = lookupJoin jEnv jv
        us = lookupAllVars vEnv args
        (u, st1) = allocNode OpJump 0 TUnit r us (ArgJump jr) st
    in (reverse stmtsRev, u, st1)

  lowerRegionBody r _ lEnv vEnv stmtsRev (TJumpLoop lv args) st =
    let lr = lookupLoop lEnv lv
        us = lookupAllVars vEnv args
        (u, st1) = allocNode OpJump 0 TUnit r us (ArgJump lr) st
    in (reverse stmtsRev, u, st1)

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (TSwitch scrut arms defArm) st =
    let us = lookupVar vEnv scrut
        (armPairs, st1) = lowerArms r jEnv lEnv vEnv arms st
        (defRgn, st2) = buildSubRegionSpecs (Just r) RgnSwitchArm jEnv lEnv vEnv [] defArm st1
        (u, st3) = allocNode OpSwitch 0 TUnit r [us] (ArgSwitch armPairs defRgn) st2
    in (reverse stmtsRev, u, st3)

  lowerRegionBody r _ _ vEnv stmtsRev (TTailCall fv fnName args) st =
    let us = lookupAllVars vEnv args
        (u, st1) = allocNode OpTailCall 0 TUnit r us (ArgCall (fnVarIdx fv) fnName) st
    in (reverse stmtsRev, u, st1)

  lowerRegionBody r _ _ vEnv stmtsRev (TCrash cause loc mOp) st =
    let us = case mOp of Nothing => []; Just v => [lookupVar vEnv v]
        (u, st1) = allocNode OpCrash 0 TUnit r us (ArgCrash cause loc) st
    in (reverse stmtsRev, u, st1)

  lowerRegionBody r _ _ _ stmtsRev (TUnreachable _) st =
    let (u, st1) = allocNode OpUnreachable 0 TUnit r [] (ArgUnreachable True) st
    in (reverse stmtsRev, u, st1)

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (TWait valTy fut resumeRgn cancelRgn) st =
    let uf = lookupVar vEnv fut
        (resR, st1) = buildSubRegionSpecs (Just r) RgnWaitResume jEnv lEnv vEnv [(valTy, Owned)] resumeRgn st
        (canR, st2) = buildSubRegionSpecs (Just r) RgnWaitCancel jEnv lEnv vEnv [] cancelRgn st1
        (u, st3) = allocNode OpWait 0 TUnit r [uf] (ArgWait resR canR) st2
    in (reverse stmtsRev, u, st3)

  public export
  lowerArms : RegionId -> Env joins RegionId -> Env loops RegionId -> Env ctx UOpId ->
              List (Integer, Region tenv sigs ph joins loops ctx retT) ->
              BuildState -> (List (Integer, RegionId), BuildState)
  lowerArms _ _ _ _ [] st = ([], st)
  lowerArms r jEnv lEnv vEnv ((k, arm) :: rest) st =
    let (ar, st1) = buildSubRegionSpecs (Just r) RgnSwitchArm jEnv lEnv vEnv [] arm st
        (ps, st2) = lowerArms r jEnv lEnv vEnv rest st1
    in ((k, ar) :: ps, st2)

  public export
  buildSubRegionSpecs : Maybe RegionId -> RegionKind -> Env joins RegionId -> Env loops RegionId ->
                        Env ctx UOpId -> (pSpecs : List (Ty, OwnershipMode)) ->
                        Region tenv sigs ph joins loops (map Builtin.fst pSpecs ++ ctx) retT ->
                        BuildState -> (RegionId, BuildState)
  buildSubRegionSpecs parentRgn kind jEnv lEnv outerEnv pSpecs body st =
    let rid = st.nextRgn
        st0 = enterRegionState st
        (pIds, pEnv, st1) = allocParamsEnv rid 0 pSpecs st0
        (bStmts, bTerm, st2) = lowerRegionBody rid jEnv lEnv (appendEnv pEnv outerEnv) [] body st1
        rNode = MkRegionNode rid parentRgn kind pIds bStmts bTerm
        st3 = finishRegionState rNode st2
    in (rid, st3)

||| Lower an intrinsically typed function to the flat C++-mirror arena with scoped hash-consing.
public export
lowerToArena : TypedFn tenv sigs ph -> FnGraph
lowerToArena fn =
  let rid = initBuild.nextRgn
      st0 = enterRegionState initBuild
      (pIds, pEnv, st1) = allocParamsEnv rid 0 fn.params st0
      (bStmts, bTerm, st2) = lowerRegionBody rid ENil ENil pEnv [] fn.body st1
      rNode = MkRegionNode rid Nothing RgnFnBody pIds bStmts bTerm
      st3 = finishRegionState rNode st2
  in MkFnGraph fn.fnName fn.params fn.retTy rid (reverse st3.nodesRev) (reverse st3.rgnsRev)

-- Lookup helpers

public export
lookupNode : UOpId -> List UOpNode -> Maybe UOpNode
lookupNode _ [] = Nothing
lookupNode u (n :: ns) = if n.nodeId == u then Just n else lookupNode u ns

public export
lookupRegion : RegionId -> List RegionNode -> Maybe RegionNode
lookupRegion _ [] = Nothing
lookupRegion r (g :: gs) = if g.rgnId == r then Just g else lookupRegion r gs

||| Dominance check on verified acyclic region trees.
public export
dominates : List RegionNode -> RegionId -> RegionId -> Bool
dominates rgns anc cur = go rgns cur
  where
    go : List RegionNode -> RegionId -> Bool
    go [] r = r == anc
    go (_ :: rest) r =
      if r == anc then True
      else case lookupRegion r rgns of
        Nothing => False
        Just rn => case rn.parent of
                     Nothing => False
                     Just p  => go rest p

-- Independent Complete Structural + Type Arena Verifier

public export
data VerifyError
  = ErrMissingRegion RegionId
  | ErrMissingNode UOpId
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
  | ErrParamWrongOwner UOpId RegionId RegionId
  | ErrOperandNotDominating UOpId RegionId RegionId
  | ErrUseBeforeDef UOpId UOpId RegionId
  | ErrCyclicPureDag UOpId
  | ErrIsolationBreach RegionId UOpId
  | ErrCyclicJoin RegionId RegionId
  | ErrBadJumpTarget RegionId RegionId
  | ErrJumpArgMismatch RegionId RegionId
  | ErrBadChildRegion RegionId RegionId
  | ErrDuplicateSwitchKey UOpId Integer
  | ErrUntrustedUnreachable UOpId
  | ErrTypeMismatch UOpId String

public export
Eq VerifyError where
  ErrMissingRegion a == ErrMissingRegion b = a == b
  ErrMissingNode a == ErrMissingNode b = a == b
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
  ErrParamWrongOwner u1 a1 b1 == ErrParamWrongOwner u2 a2 b2 = u1 == u2 && a1 == a2 && b1 == b2
  ErrOperandNotDominating u1 a1 b1 == ErrOperandNotDominating u2 a2 b2 = u1 == u2 && a1 == a2 && b1 == b2
  ErrUseBeforeDef a1 b1 r1 == ErrUseBeforeDef a2 b2 r2 = a1 == a2 && b1 == b2 && r1 == r2
  ErrCyclicPureDag a == ErrCyclicPureDag b = a == b
  ErrIsolationBreach r1 u1 == ErrIsolationBreach r2 u2 = r1 == r2 && u1 == u2
  ErrCyclicJoin a1 b1 == ErrCyclicJoin a2 b2 = a1 == a2 && b1 == b2
  ErrBadJumpTarget a1 b1 == ErrBadJumpTarget a2 b2 = a1 == a2 && b1 == b2
  ErrJumpArgMismatch a1 b1 == ErrJumpArgMismatch a2 b2 = a1 == a2 && b1 == b2
  ErrBadChildRegion a1 b1 == ErrBadChildRegion a2 b2 = a1 == a2 && b1 == b2
  ErrDuplicateSwitchKey u1 k1 == ErrDuplicateSwitchKey u2 k2 = u1 == u2 && k1 == k2
  ErrUntrustedUnreachable a == ErrUntrustedUnreachable b = a == b
  ErrTypeMismatch u1 s1 == ErrTypeMismatch u2 s2 = u1 == u2 && s1 == s2
  _ == _ = False

public export
Show VerifyError where
  show (ErrMissingRegion r) = "missing region r" ++ show r
  show (ErrMissingNode u) = "missing node v" ++ show u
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
  show (ErrParamWrongOwner u ownR r) = "param v" ++ show u ++ " owned by r" ++ show ownR ++ " listed in r" ++ show r
  show (ErrOperandNotDominating u defR useR) = "v" ++ show u ++ " in r" ++ show defR ++ " does not dominate r" ++ show useR
  show (ErrUseBeforeDef useU defU r) = "v" ++ show useU ++ " uses later stmt v" ++ show defU ++ " in r" ++ show r
  show (ErrCyclicPureDag u) = "cyclic pure DAG through v" ++ show u
  show (ErrIsolationBreach r u) = "isolated region r" ++ show r ++ " references outer v" ++ show u
  show (ErrCyclicJoin fromR toR) = "cyclic jump from r" ++ show fromR ++ " to join r" ++ show toR
  show (ErrBadJumpTarget fromR toR) = "invalid jump from r" ++ show fromR ++ " to r" ++ show toR
  show (ErrJumpArgMismatch fromR toR) = "jump args mismatch from r" ++ show fromR ++ " to r" ++ show toR
  show (ErrBadChildRegion p c) = "bad child region r" ++ show c ++ " under r" ++ show p
  show (ErrDuplicateSwitchKey u k) = "duplicate switch key " ++ show k ++ " at v" ++ show u
  show (ErrUntrustedUnreachable u) = "untrusted unreachable at v" ++ show u
  show (ErrTypeMismatch u msg) = "type error at v" ++ show u ++ ": " ++ msg

checkAll : (a -> Either VerifyError ()) -> List a -> Either VerifyError ()
checkAll _ [] = Right ()
checkAll f (x :: xs) = case f x of
  Left err => Left err
  Right () => checkAll f xs

checkUniqueBy : Eq k => (k -> VerifyError) -> List k -> List k -> Either VerifyError ()
checkUniqueBy _ _ [] = Right ()
checkUniqueBy mkErr seen (x :: xs) =
  if elem x seen then Left (mkErr x) else checkUniqueBy mkErr (x :: seen) xs

||| Check that region `r` reaches `root` cleanly with no cycles (bounded by `rgns` length).
checkReachesRoot : List RegionNode -> RegionId -> RegionId -> Either VerifyError ()
checkReachesRoot rgns root start = go rgns [] start
  where
    go : List RegionNode -> List RegionId -> RegionId -> Either VerifyError ()
    go _ seen cur =
      if elem cur seen then Left (ErrCyclicRegionTree cur)
      else if cur == root then Right ()
      else case lookupRegion cur rgns of
        Nothing => Left (ErrMissingRegion cur)
        Just rn => case rn.parent of
          Nothing => Left (ErrOrphanRegion cur)
          Just p  => case rgns of
            [] => Left (ErrOrphanRegion cur)
            _  => goStep (length rgns) (cur :: seen) p
      where
        goStep : Nat -> List RegionId -> RegionId -> Either VerifyError ()
        goStep Z _ c = Left (ErrCyclicRegionTree c)
        goStep (S k) vis c =
          if elem c vis then Left (ErrCyclicRegionTree c)
          else if c == root then Right ()
          else case lookupRegion c rgns of
            Nothing => Left (ErrMissingRegion c)
            Just rn => case rn.parent of
              Nothing => Left (ErrOrphanRegion c)
              Just p  => goStep k (c :: vis) p

indexInList : Eq a => a -> List a -> Maybe Nat
indexInList _ [] = Nothing
indexInList x (y :: ys) = if x == y then Just 0 else map S (indexInList x ys)

checkNoDupKeys : UOpId -> List Integer -> List Integer -> Either VerifyError ()
checkNoDupKeys _ _ [] = Right ()
checkNoDupKeys u seen (k :: ks) =
  if elem k seen then Left (ErrDuplicateSwitchKey u k) else checkNoDupKeys u (k :: seen) ks

countZeroBits : Bits64 -> Nat -> Nat -> Nat
countZeroBits _ _ Z = 0
countZeroBits mask idx (S rem) =
  let bit : Bits64 = cast (pow2 idx)
      here : Nat = if (mask .&. bit) == 0 then 1 else 0
  in here + countZeroBits mask (S idx) rem
  where
    pow2 : Nat -> Integer
    pow2 Z     = 1
    pow2 (S k) = 2 * pow2 k

filterInitializedTys : Bits64 -> Nat -> List Ty -> List Ty
filterInitializedTys _ _ [] = []
filterInitializedTys mask idx (t :: ts) =
  let bit : Bits64 = cast (pow2 idx)
  in if (mask .&. bit) == 0
       then t :: filterInitializedTys mask (S idx) ts
       else filterInitializedTys mask (S idx) ts
  where
    pow2 : Nat -> Integer
    pow2 Z     = 1
    pow2 (S k) = 2 * pow2 k

isIsolatedKind : RegionKind -> Bool
isIsolatedKind RgnUpdateBody = True
isIsolatedKind RgnLambda     = True
isIsolatedKind RgnMemo       = True
isIsolatedKind _             = False

||| Verified wrapper minted exclusively by `verifyFn`.
public export
record VerifiedFn where
  constructor MkVerifiedFn
  verifiedPhase : Phase
  graph         : FnGraph

||| Complete independent structural + type verifier for flat arena graphs.
public export
verifyFn : Phase -> TypeEnv -> List FnSig -> FnGraph -> Either VerifyError VerifiedFn
verifyFn ph tenv sigs fg = do
  -- 1. Root region must exist with parent = Nothing and kind = RgnFnBody
  case lookupRegion fg.root fg.regions of
    Nothing => Left (ErrMissingRegion fg.root)
    Just rootRn =>
      if rootRn.parent == Nothing && rootRn.kind == RgnFnBody
        then Right ()
        else Left (ErrBadRootRegion fg.root)
  -- 2. Unique node IDs and unique region IDs
  checkUniqueBy ErrDuplicateNodeId [] (map (.nodeId) fg.nodes)
  checkUniqueBy ErrDuplicateRegionId [] (map (.rgnId) fg.regions)
  -- 3. Every region reaches root with zero cycles and zero orphans
  checkAll (\rn => checkReachesRoot fg.regions fg.root rn.rgnId) fg.regions
  -- 4. Unique statements across all regions + every RoleStmt scheduled
  let allStmtIds = concatMap (.stmts) fg.regions
  checkUniqueBy ErrDuplicateEffectfulStmt [] allStmtIds
  -- 5. Pure DAG acyclicity check (3-color DFS threading visited set -> O(|V|+|E|))
  _ <- checkAllPure (length fg.nodes) [] fg.nodes
  -- 6. Check every node (phase, scheduling, types, dominance, isolation, children)
  checkAll (checkNode allStmtIds) fg.nodes
  -- 7. Check every region (params, stmts causal order, terminator, jumps)
  checkAll checkRegion fg.regions
  Right (MkVerifiedFn ph fg)
  where
    mutual
      checkPureAcyclic : Nat -> List UOpId -> List UOpId -> UOpId -> Either VerifyError (List UOpId)
      checkPureAcyclic Z _ _ u = Left (ErrCyclicPureDag u)
      checkPureAcyclic (S k) stack done u =
        if elem u done then Right done
        else if elem u stack then Left (ErrCyclicPureDag u)
        else case lookupNode u fg.nodes of
          Nothing => Left (ErrMissingNode u)
          Just nd =>
            if opRole nd.op /= RolePure then Right (u :: done)
            else do
              done' <- checkPureList k (u :: stack) done nd.src
              Right (u :: done')

      checkPureList : Nat -> List UOpId -> List UOpId -> List UOpId -> Either VerifyError (List UOpId)
      checkPureList _ _ done [] = Right done
      checkPureList k stack done (u :: us) = do
        done1 <- checkPureAcyclic k stack done u
        checkPureList k stack done1 us

      checkAllPure : Nat -> List UOpId -> List UOpNode -> Either VerifyError (List UOpId)
      checkAllPure _ done [] = Right done
      checkAllPure k done (nd :: ns) =
        if opRole nd.op /= RolePure then checkAllPure k done ns
        else do
          done1 <- checkPureAcyclic k [] done nd.nodeId
          checkAllPure k done1 ns

    checkChild : RegionId -> RegionKind -> RegionId -> Either VerifyError ()
    checkChild parentR expectedKind childR =
      case lookupRegion childR fg.regions of
        Nothing => Left (ErrMissingRegion childR)
        Just rn =>
          if rn.parent == Just parentR && rn.kind == expectedKind
            then Right ()
            else Left (ErrBadChildRegion parentR childR)

    srcTys : List UOpId -> Either VerifyError (List Ty)
    srcTys [] = Right []
    srcTys (u :: us) = do
      nd <- case lookupNode u fg.nodes of
              Nothing => Left (ErrMissingNode u)
              Just n  => Right n
      rest <- srcTys us
      Right (nd.ty :: rest)

    checkNodeTypes : UOpNode -> Either VerifyError ()
    checkNodeTypes nd = do
      tys <- srcTys nd.src
      case (nd.op, nd.arg) of
        (OpConst, ArgConst c) =>
          if isNil tys && nd.ty == constTy c then Right ()
          else Left (ErrTypeMismatch nd.nodeId "const type mismatch")
        (OpParam, ArgParamSlot _ _) =>
          if isNil tys then Right () else Left (ErrTypeMismatch nd.nodeId "param must take 0 srcs")
        (OpAlu, ArgAlu aop) =>
          if aluTypesOk aop tys nd.ty then Right ()
          else Left (ErrTypeMismatch nd.nodeId ("bad alu types for " ++ show aop))
        (OpCast, ArgCast cop) =>
          case tys of
            [tIn] => if castTypesOk cop tIn nd.ty then Right ()
                     else Left (ErrTypeMismatch nd.nodeId ("bad cast " ++ show cop))
            _ => Left (ErrTypeMismatch nd.nodeId "cast expects 1 operand")
        (OpWhere, ArgNone) =>
          case tys of
            [TBool, t1, t2] => if t1 == t2 && nd.ty == t1 then Right ()
                               else Left (ErrTypeMismatch nd.nodeId "where branch types mismatch")
            _ => Left (ErrTypeMismatch nd.nodeId "where expects (bool, a, a)")
        (OpGuard, ArgGuard gk _ _) =>
          if guardTypesOk gk tys nd.ty then Right ()
          else Left (ErrTypeMismatch nd.nodeId ("bad guard types for " ++ show gk))
        (OpJoin, ArgRegion jr) => checkChild nd.home RgnJoin jr
        (OpLoop, ArgRegion lr) => checkChild nd.home RgnLoop lr
        (OpSwitch, ArgSwitch arms defR) => do
          case tys of
            [st] => if isScrutTyBool st then Right ()
                    else Left (ErrTypeMismatch nd.nodeId "switch scrutinee must be int/bool/char")
            _ => Left (ErrTypeMismatch nd.nodeId "switch expects 1 scrutinee")
          checkNoDupKeys nd.nodeId [] (map Builtin.fst arms)
          checkAll (\(_, ar) => checkChild nd.home RgnSwitchArm ar) arms
          checkChild nd.home RgnSwitchArm defR
        (OpWait, ArgWait resR canR) => do
          case tys of
            [THandle] => Right ()
            _ => Left (ErrTypeMismatch nd.nodeId "wait expects handle")
          checkChild nd.home RgnWaitResume resR
          checkChild nd.home RgnWaitCancel canR
        (OpCon, ArgCon sid cid hmask) =>
          case lookupCtorFields tenv sid cid of
            Nothing => Left (ErrTypeMismatch nd.nodeId "unknown sum/ctor in con")
            Just allF =>
              let expectedSrc = filterInitializedTys hmask 0 allF
              in if tys == expectedSrc && nd.ty == TSum sid then Right ()
                 else Left (ErrTypeMismatch nd.nodeId "con field types mismatch")
        (OpField, ArgField sid cid fidx) =>
          case (tys, lookupFieldTy tenv sid cid fidx) of
            ([TSum s'], Just fty) =>
              if s' == sid && nd.ty == fty then Right ()
              else Left (ErrTypeMismatch nd.nodeId "field projection type mismatch")
            _ => Left (ErrTypeMismatch nd.nodeId "invalid field projection")
        (OpTag, ArgNone) =>
          case tys of
            [TSum _] => if nd.ty == TInt W32 Unsigned then Right ()
                        else Left (ErrTypeMismatch nd.nodeId "tag must return u32")
            _ => Left (ErrTypeMismatch nd.nodeId "tag expects sum")
        (OpLambda, ArgLambda _ lamR) => checkChild nd.home RgnLambda lamR
        (OpApply, ArgNone) =>
          case tys of
            (TClosure _ :: _) => Right ()
            _ => Left (ErrTypeMismatch nd.nodeId "apply expects closure")
        (OpMemoDelay, ArgMemoDelay _ memoR) => checkChild nd.home RgnMemo memoR
        (OpMemoForce, ArgMemoForce _ _) =>
          case tys of
            [TMemo a] => if nd.ty == a then Right ()
                         else Left (ErrTypeMismatch nd.nodeId "memo_force return mismatch")
            _ => Left (ErrTypeMismatch nd.nodeId "memo_force expects memo")
        (OpArrayBuild, ArgArrayBuild rk bR) => do
          checkChild nd.home RgnArrayBody bR
          case nd.ty of
            TArray rk' _ =>
              if rk == rk' && length tys == rk && all (== TInt W64 Signed) tys then Right ()
              else Left (ErrTypeMismatch nd.nodeId "array_build rank/extents mismatch")
            _ => Left (ErrTypeMismatch nd.nodeId "array_build must return TArray")
        (OpArrayIndex, ArgNone) =>
          case tys of
            (TArray rk elemT :: idxs) =>
              if length idxs == rk && all (== TInt W64 Signed) idxs && nd.ty == elemT then Right ()
              else Left (ErrTypeMismatch nd.nodeId "array_index rank/elem mismatch")
            _ => Left (ErrTypeMismatch nd.nodeId "array_index expects TArray")
        (OpArrayView, ArgArrayView outRk) =>
          case (tys, nd.ty) of
            (TArray _ elemT :: rest, TArray outRk' elemT') =>
              if outRk == outRk' && elemT == elemT' && length rest == S (outRk + outRk) && all (== TInt W64 Signed) rest
                then Right ()
                else Left (ErrTypeMismatch nd.nodeId "array_view rank/stride mismatch")
            _ => Left (ErrTypeMismatch nd.nodeId "array_view type mismatch")
        (OpRange, ArgRange _ bR) => do
          checkChild nd.home RgnRangeBody bR
          if tys == [TInt W64 Signed]
            then Right ()
            else Left (ErrTypeMismatch nd.nodeId "range expects i64 extent")
        (OpReduce, ArgReduce _ bR) => do
          checkChild nd.home RgnReduceBody bR
          case tys of
            [TInt W64 Signed, accT] => if nd.ty == accT then Right ()
                                       else Left (ErrTypeMismatch nd.nodeId "reduce acc type mismatch")
            _ => Left (ErrTypeMismatch nd.nodeId "reduce expects (i64, acc)")
        (OpBarrier, ArgNone) => Right ()
        (OpAlloc, ArgAlloc _) =>
          if tys == [TInt W64 Signed] then Right ()
          else Left (ErrTypeMismatch nd.nodeId "alloc expects i64 count")
        (OpLoad, ArgLoad _) =>
          case tys of
            [TLArray 1 a, TInt W64 Signed]  => if nd.ty == a then Right () else Left (ErrTypeMismatch nd.nodeId "load larray mismatch")
            [TIOArray a, TInt W64 Signed]   => if nd.ty == a then Right () else Left (ErrTypeMismatch nd.nodeId "load ioarray mismatch")
            [TIORef a]                      => if nd.ty == a then Right () else Left (ErrTypeMismatch nd.nodeId "load ioref mismatch")
            [TBuffer, TInt W64 Signed]      => if isUnboxedScalar nd.ty then Right () else Left (ErrTypeMismatch nd.nodeId "load buffer expects scalar")
            _ => Left (ErrTypeMismatch nd.nodeId "invalid load target")
        (OpStore, ArgStore _) =>
          case tys of
            [TLArray 1 a, TInt W64 Signed, v] => if a == v then Right () else Left (ErrTypeMismatch nd.nodeId "store larray mismatch")
            [TIOArray a, TInt W64 Signed, v]  => if a == v then Right () else Left (ErrTypeMismatch nd.nodeId "store ioarray mismatch")
            [TIORef a, v]                     => if a == v then Right () else Left (ErrTypeMismatch nd.nodeId "store ioref mismatch")
            [TBuffer, TInt W64 Signed, v]     => if isUnboxedScalar v then Right () else Left (ErrTypeMismatch nd.nodeId "store buffer expects scalar")
            _ => Left (ErrTypeMismatch nd.nodeId "invalid store target")
        (OpExchange, ArgNone) =>
          case tys of
            [TLArray 1 a, TInt W64 Signed, v] =>
              if a == v && nd.ty == a then Right () else Left (ErrTypeMismatch nd.nodeId "exchange type mismatch")
            [TIOArray a, TInt W64 Signed, v] =>
              if a == v && nd.ty == a then Right () else Left (ErrTypeMismatch nd.nodeId "exchange ioarray mismatch")
            [TIORef a, v] =>
              if a == v && nd.ty == a then Right () else Left (ErrTypeMismatch nd.nodeId "exchange ioref mismatch")
            _ => Left (ErrTypeMismatch nd.nodeId "exchange expects (larr/ioarr, i64, a) or (ioref, a)")
        (OpSwap, ArgNone) =>
          case tys of
            [TLArray 1 _, TInt W64 Signed, TInt W64 Signed] => Right ()
            [TIOArray _, TInt W64 Signed, TInt W64 Signed]  => Right ()
            _ => Left (ErrTypeMismatch nd.nodeId "swap expects (larr/ioarr, i64, i64)")
        (OpArrayUpdate, ArgArrayUpdate uR) => do
          checkChild nd.home RgnUpdateBody uR
          case tys of
            [TLArray 1 _, TInt W64 Signed] => Right ()
            _ => Left (ErrTypeMismatch nd.nodeId "array_update expects (larr, i64)")
        (OpStrConcat, ArgNone) =>
          if nd.ty == TStr then Right () else Left (ErrTypeMismatch nd.nodeId "str_concat must return str")
        (OpStrWrite, ArgNone) =>
          case tys of
            (TBuilder :: _) => if nd.ty == TBuilder then Right ()
                               else Left (ErrTypeMismatch nd.nodeId "str_write must return builder")
            _ => Left (ErrTypeMismatch nd.nodeId "str_write expects builder")
        (OpDup, ArgNone) =>
          if length tys == 1 then Right () else Left (ErrTypeMismatch nd.nodeId "dup expects 1 arg")
        (OpDrop, ArgDrop dk) =>
          case (dk, tys) of
            (DropToken, [TReuseTok])      => Right ()
            (DropMaybeToken, [TReuseTok]) => Right ()
            (DropToken, _)                => Left (ErrTypeMismatch nd.nodeId "drop.token expects reuse_tok")
            (DropMaybeToken, _)           => Left (ErrTypeMismatch nd.nodeId "drop.maybe_token expects reuse_tok")
            (_, [_])                      => Right ()
            _                             => Left (ErrTypeMismatch nd.nodeId "drop expects 1 arg")
        (OpIsUnique, ArgNone) =>
          if length tys == 1 && nd.ty == TBool then Right ()
          else Left (ErrTypeMismatch nd.nodeId "is_unique expects 1 arg -> bool")
        (OpReset, ArgNone) =>
          case tys of
            [TSum _] => if nd.ty == TReuseTok then Right ()
                        else Left (ErrTypeMismatch nd.nodeId "reset must return reuse_tok")
            _ => Left (ErrTypeMismatch nd.nodeId "reset expects sum cell")
        (OpReuse, ArgReuse sid cid _) =>
          case (tys, lookupCtorFields tenv sid cid) of
            (TReuseTok :: fTys, Just expF) =>
              if fTys == expF && nd.ty == TSum sid then Right ()
              else Left (ErrTypeMismatch nd.nodeId "reuse field types mismatch")
            _ => Left (ErrTypeMismatch nd.nodeId "reuse expects (reuse_tok, fields...)")
        (OpHole, ArgHole HoleRoot) =>
          case nd.ty of
            THolePtr _ => if isNil tys then Right () else Left (ErrTypeMismatch nd.nodeId "hole.root takes 0 args")
            _ => Left (ErrTypeMismatch nd.nodeId "hole.root must return THolePtr")
        (OpHole, ArgHole (HoleField _)) =>
          case (tys, nd.ty) of
            ([TSum _], THolePtr _) => Right ()
            _ => Left (ErrTypeMismatch nd.nodeId "hole.field expects sum -> THolePtr")
        (OpHole, ArgHole HoleFill) =>
          case tys of
            [THolePtr a, v] => if a == v && nd.ty == TUnit then Right ()
                               else Left (ErrTypeMismatch nd.nodeId "hole.fill type mismatch")
            _ => Left (ErrTypeMismatch nd.nodeId "hole.fill expects (THolePtr a, a)")
        (OpHole, ArgHole HoleTake) =>
          case tys of
            [THolePtr a] => if nd.ty == a then Right ()
                            else Left (ErrTypeMismatch nd.nodeId "hole.take type mismatch")
            _ => Left (ErrTypeMismatch nd.nodeId "hole.take expects THolePtr a")
        (OpFrameOp, ArgFrame _ _) => Right ()
        (OpCall, ArgCall _ nm) =>
          case lookupFnSigByName nm sigs of
            Nothing => Right () -- allow standalone functions when sigs is empty
            Just sig =>
              if tys == map Builtin.fst sig.params && nd.ty == sig.retTy then Right ()
              else Left (ErrTypeMismatch nd.nodeId ("call @" ++ nm ++ " signature mismatch"))
        (OpTailCall, ArgCall _ nm) =>
          case lookupFnSigByName nm sigs of
            Nothing => Right ()
            Just sig =>
              if tys == map Builtin.fst sig.params && sig.retTy == fg.retTy then Right ()
              else Left (ErrTypeMismatch nd.nodeId ("tail_call @" ++ nm ++ " signature mismatch"))
        (OpExtCall, ArgExtSym sid _) =>
          case lookupExtSym sid coreExtSyms of
            Nothing => Right ()
            Just sym =>
              let matchTy : Ty -> Ty -> Bool
                  matchTy a e =
                    a == e
                    || (case (a, e) of (TIOArray _, TIOArray TUnit) => True; _ => False)
                    || ((a == TInt W64 Signed || a == THandle) && (e == TInt W64 Signed || e == THandle))
                    || ((a == TInt W32 Signed || a == TChar) && (e == TInt W32 Signed || e == TChar))
                  matchList : List Ty -> List Ty -> Bool
                  matchList [] [] = True
                  matchList (x :: xs) (y :: ys) = matchTy x y && matchList xs ys
                  matchList _ _ = False
              in if matchList tys (map Builtin.fst sym.params) && matchTy nd.ty sym.ret then Right ()
                 else Left (ErrTypeMismatch nd.nodeId ("ext_call @" ++ sym.name ++ " signature mismatch"))
        (OpReturn, ArgNone) =>
          if length tys <= 1 then Right ()
          else Left (ErrTypeMismatch nd.nodeId "return expects 0 or 1 val")
        (OpJump, ArgJump _) => Right ()
        (OpCrash, ArgCrash _ _) => Right ()
        (OpUnreachable, ArgUnreachable True) => Right ()
        (OpUnreachable, ArgUnreachable False) => Left (ErrUntrustedUnreachable nd.nodeId)
        _ => Left (ErrTypeMismatch nd.nodeId ("mismatched arg payload for " ++ show nd.op))

    checkNode : List UOpId -> UOpNode -> Either VerifyError ()
    checkNode stmtIds nd = do
      if not (allowedInPhase ph nd.op)
        then Left (ErrPhaseViolation ph nd.op nd.nodeId)
        else Right ()
      -- Every non-pure, non-param, non-term stmt MUST be scheduled in stmts
      -- (except pure hash-consed ext_calls).
      let isPureExt = case (nd.op, nd.arg) of
            (OpExtCall, ArgExtSym sid _) =>
              case lookupExtSym sid coreExtSyms of
                Just sym => extCanHashCons sym
                Nothing  => False
            _ => False
      if opRole nd.op == RoleStmt && not isPureExt && not (elem nd.nodeId stmtIds)
        then Left (ErrFloatingStmt nd.op nd.nodeId)
        else Right ()
      case nd.arg of
        ArgUnreachable False => Left (ErrUntrustedUnreachable nd.nodeId)
        _ => Right ()
      homeRn <- case lookupRegion nd.home fg.regions of
                  Nothing => Left (ErrMissingRegion nd.home)
                  Just rn => Right rn
      checkAll (\s => case lookupNode s fg.nodes of
                        Nothing => Left (ErrMissingNode s)
                        Just sn => do
                          if isIsolatedKind homeRn.kind && sn.home /= nd.home
                            then Left (ErrIsolationBreach nd.home s)
                            else Right ()
                          if dominates fg.regions sn.home nd.home
                            then Right ()
                            else Left (ErrOperandNotDominating s sn.home nd.home))
               nd.src
      checkNodeTypes nd

    checkJump : RegionId -> List UOpId -> RegionId -> Either VerifyError ()
    checkJump fromR argIds toR =
      case lookupRegion toR fg.regions of
        Nothing => Left (ErrMissingRegion toR)
        Just target => do
          case target.kind of
            RgnJoin =>
              if dominates fg.regions toR fromR
                then Left (ErrCyclicJoin fromR toR)
                else Right ()
            RgnLoop =>
              if dominates fg.regions toR fromR || target.parent == Just fromR
                then Right ()
                else Left (ErrBadJumpTarget fromR toR)
            _ => Left (ErrBadJumpTarget fromR toR)
          argTs <- srcTys argIds
          parTs <- srcTys target.params
          if argTs == parTs
            then Right ()
            else Left (ErrJumpArgMismatch fromR toR)

    checkCausalStmts : RegionId -> List UOpId -> List UOpId -> Either VerifyError ()
    checkCausalStmts _ _ [] = Right ()
    checkCausalStmts rid allStmts (u :: rest) =
      case lookupNode u fg.nodes of
        Nothing => Left (ErrMissingNode u)
        Just nd => do
          if opRole nd.op == RoleTerm
            then Left (ErrTerminatorInStmts nd.op u)
            else Right ()
          myPos <- case indexInList u allStmts of
                     Nothing => Left (ErrMissingNode u)
                     Just p  => Right p
          checkAll (\s => checkOperandBefore rid allStmts myPos u s) nd.src
          checkCausalStmts rid allStmts rest
      where
        checkOperandBefore : RegionId -> List UOpId -> Nat -> UOpId -> UOpId -> Either VerifyError ()
        checkOperandBefore curR stmtsList pos userId opId =
          case lookupNode opId fg.nodes of
            Nothing => Left (ErrMissingNode opId)
            Just sn =>
              if sn.home /= curR then Right ()
              else case indexInList opId stmtsList of
                Nothing => Right () -- param or pure node
                Just defPos =>
                  if defPos < pos then Right ()
                  else Left (ErrUseBeforeDef userId opId curR)

    checkRegion : RegionNode -> Either VerifyError ()
    checkRegion rn = do
      checkParams 0 rn.params
      checkCausalStmts rn.rgnId rn.stmts rn.stmts
      case lookupNode rn.term fg.nodes of
        Nothing => Left (ErrMissingNode rn.term)
        Just tn => do
          if opRole tn.op /= RoleTerm
            then Left (ErrNonTerminatorAsTerm tn.op rn.term)
            else Right ()
          case tn.arg of
            ArgJump toR => checkJump rn.rgnId tn.src toR
            _ => Right ()
          if isFnReturningRgn (S (length fg.regions)) rn.rgnId && tn.op == OpReturn
            then case tn.src of
              [rv] => case lookupNode rv fg.nodes of
                        Just rvNd => if rvNd.ty == fg.retTy then Right ()
                                     else Left (ErrTypeMismatch tn.nodeId "return type != fn retTy")
                        Nothing => Left (ErrMissingNode rv)
              _ => Right ()
            else Right ()
      where
        isValueSubRgn : RegionKind -> Bool
        isValueSubRgn RgnLambda     = True
        isValueSubRgn RgnMemo       = True
        isValueSubRgn RgnArrayBody  = True
        isValueSubRgn RgnRangeBody  = True
        isValueSubRgn RgnReduceBody = True
        isValueSubRgn RgnUpdateBody = True
        isValueSubRgn _             = False

        isFnReturningRgn : Nat -> RegionId -> Bool
        isFnReturningRgn Z _ = False
        isFnReturningRgn (S fuel) rid =
          case lookupRegion rid fg.regions of
            Nothing => False
            Just r  =>
              if isValueSubRgn r.kind then False
              else if r.rgnId == fg.root then True
              else maybe False (isFnReturningRgn fuel) r.parent

        checkParams : Nat -> List UOpId -> Either VerifyError ()
        checkParams _ [] = Right ()
        checkParams idx (p :: ps) =
          case lookupNode p fg.nodes of
            Nothing => Left (ErrMissingNode p)
            Just pn =>
              if pn.op == OpParam && pn.home == rn.rgnId &&
                 (case pn.arg of ArgParamSlot i _ => i == idx; _ => False)
                then checkParams (S idx) ps
                else Left (ErrParamWrongOwner p pn.home rn.rgnId)

-- Post-Memory Perceus Linear Ownership & Capability Checker

public export
data OwnershipError
  = ErrUseAfterConsume UOpId
  | ErrConsumeBorrowed UOpId
  | ErrDupLinearCapability UOpId
  | ErrLeakAtTerminator (List UOpId) RegionId
  | ErrBranchOwnershipMismatch RegionId (List UOpId) (List UOpId)
  | ErrPrematureHoleTake UOpId
  | ErrDoubleHoleFillStatic UOpId

public export
Eq OwnershipError where
  ErrUseAfterConsume a == ErrUseAfterConsume b = a == b
  ErrConsumeBorrowed a == ErrConsumeBorrowed b = a == b
  ErrDupLinearCapability a == ErrDupLinearCapability b = a == b
  ErrLeakAtTerminator a r1 == ErrLeakAtTerminator b r2 = a == b && r1 == r2
  ErrBranchOwnershipMismatch r1 a1 b1 == ErrBranchOwnershipMismatch r2 a2 b2 = r1 == r2 && a1 == a2 && b1 == b2
  ErrPrematureHoleTake a == ErrPrematureHoleTake b = a == b
  ErrDoubleHoleFillStatic a == ErrDoubleHoleFillStatic b = a == b
  _ == _ = False

public export
Show OwnershipError where
  show (ErrUseAfterConsume u) = "use of already-consumed owned/linear v" ++ show u
  show (ErrConsumeBorrowed u) = "cannot consume borrowed v" ++ show u
  show (ErrDupLinearCapability u) = "cannot DUP strictly linear capability v" ++ show u
  show (ErrLeakAtTerminator us r) = "leaked owned values " ++ show us ++ " at terminator of r" ++ show r
  show (ErrBranchOwnershipMismatch r a b) = "branch ownership mismatch in r" ++ show r ++ ": " ++ show a ++ " vs " ++ show b
  show (ErrPrematureHoleTake u) = "hole.take before hole.fill on v" ++ show u
  show (ErrDoubleHoleFillStatic u) = "double hole.fill on v" ++ show u

isStrictlyLinearTy : Ty -> Bool
isStrictlyLinearTy TReuseTok    = True
isStrictlyLinearTy (THolePtr _) = True
isStrictlyLinearTy TBuilder     = True
isStrictlyLinearTy _            = False

record OwnState where
  constructor MkOwnState
  owned    : List (UOpId, Nat)   -- live owned reference count per SSA id
  borrowed : List UOpId          -- borrowed SSA ids (must never be consumed)
  filledH  : List UOpId          -- holes statically known filled

addOwn : UOpId -> OwnState -> OwnState
addOwn u st = { owned := inc u st.owned } st
  where
    inc : UOpId -> List (UOpId, Nat) -> List (UOpId, Nat)
    inc k [] = [(k, 1)]
    inc k ((k', n) :: rs) = if k == k' then (k, S n) :: rs else (k', n) :: inc k rs

consumeOwn : FnGraph -> UOpId -> OwnState -> Either OwnershipError OwnState
consumeOwn fg u st =
  case lookupNode u fg.nodes of
    Just nd =>
      if nd.op == OpConst || (nd.op == OpCon && (nd.flags .&. 1) /= 0) then Right st
      else if not (isManagedTy nd.ty) && not (isStrictlyLinearTy nd.ty) then Right st
      else case dec u st.owned of
        Just ow' => Right ({ owned := ow' } st)
        Nothing  =>
          if elem u st.borrowed then Left (ErrConsumeBorrowed u)
          else Left (ErrUseAfterConsume u)
    Nothing => Right st
  where
    dec : UOpId -> List (UOpId, Nat) -> Maybe (List (UOpId, Nat))
    dec _ [] = Nothing
    dec k ((k', S Z) :: rs) = if k == k' then Just rs else map ((k', 1) ::) (dec k rs)
    dec k ((k', S (S m)) :: rs) = if k == k' then Just ((k, S m) :: rs) else map ((k', S (S m)) ::) (dec k rs)
    dec k ((k', Z) :: rs) = if k == k' then Nothing else map ((k', Z) ::) (dec k rs)

consumeAllOwn : FnGraph -> List UOpId -> OwnState -> Either OwnershipError OwnState
consumeAllOwn _ [] st = Right st
consumeAllOwn fg (u :: us) st = do
  st1 <- consumeOwn fg u st
  consumeAllOwn fg us st1

liveOwnedIds : OwnState -> List UOpId
liveOwnedIds st = map Builtin.fst st.owned

||| Verify Perceus linear ownership discipline on `PhPostMemory` / `PhPostFrames` graphs.
||| Checks that every `Owned` value, `TReuseTok`, `THolePtr`, and `TBuilder` is
||| consumed/dropped exactly once along every path with zero leaks and zero double-use.
public export
verifyPerceus : Phase -> List FnSig -> FnGraph -> Either OwnershipError ()
verifyPerceus ph sigs fg =
  if phaseOrd ph < phaseOrd PhPostMemory then Right ()
  else checkRegionOwn (S (length fg.regions)) fg.root (MkOwnState [] [] [])
  where
    bindRegionParams : List UOpId -> OwnState -> OwnState
    bindRegionParams [] st = st
    bindRegionParams (p :: ps) st =
      let st1 = case lookupNode p fg.nodes of
                  Just nd =>
                    case nd.arg of
                      ArgParamSlot _ Borrow => { borrowed := p :: st.borrowed } st
                      ArgParamSlot _ _ =>
                        if isManagedTy nd.ty || isStrictlyLinearTy nd.ty then addOwn p st else st
                      _ => st
                  Nothing => st
      in bindRegionParams ps st1

    consumeByModes : List (UOpId, OwnershipMode) -> OwnState -> Either OwnershipError OwnState
    consumeByModes [] st = Right st
    consumeByModes ((u, Borrow) :: rest) st = consumeByModes rest st
    consumeByModes ((u, _) :: rest) st = do
      st1 <- consumeOwn fg u st
      consumeByModes rest st1

    mutual
      stepStmt : Nat -> UOpId -> OwnState -> Either OwnershipError OwnState
      stepStmt fuel uid st =
        case lookupNode uid fg.nodes of
          Nothing => Right st
          Just nd =>
            case nd.op of
              OpDup =>
                case nd.src of
                  [v] => case lookupNode v fg.nodes of
                    Just vnd =>
                      if isStrictlyLinearTy vnd.ty then Left (ErrDupLinearCapability v)
                      else if isManagedTy vnd.ty then Right (addOwn v st)
                      else Right st
                    Nothing => Right st
                  _ => Right st
              OpDrop =>
                case nd.src of
                  [v] => consumeOwn fg v st
                  _ => Right st
              OpReset =>
                case nd.src of
                  [cell] => do
                    st1 <- consumeOwn fg cell st
                    Right (addOwn uid st1)
                  _ => Right st
              OpReuse =>
                case nd.src of
                  (tok :: fs) => do
                    st1 <- consumeOwn fg tok st
                    st2 <- consumeAllOwn fg fs st1
                    Right (addOwn uid st2)
                  _ => Right st
              OpCon => do
                st1 <- consumeAllOwn fg nd.src st
                Right (if (nd.flags .&. 1) /= 0 then st1 else addOwn uid st1)
              OpHole =>
                case (nd.arg, nd.src) of
                  (ArgHole HoleRoot, _) => Right (addOwn uid st)
                  (ArgHole (HoleField _), _) => Right (addOwn uid st)
                  (ArgHole HoleFill, [hp, val]) =>
                    if elem hp st.filledH then Left (ErrDoubleHoleFillStatic hp)
                    else do
                      st1 <- consumeOwn fg hp st
                      st2 <- consumeOwn fg val st1
                      Right ({ filledH := hp :: st2.filledH } st2)
                  (ArgHole HoleTake, [hp]) =>
                    if not (elem hp st.filledH) then Left (ErrPrematureHoleTake hp)
                    else Right (if isManagedTy nd.ty then addOwn uid st else st)
                  _ => Right st
              OpAlloc => Right (if isManagedTy nd.ty then addOwn uid st else st)
              OpArrayBuild => Right (addOwn uid st)
              OpArrayUpdate =>
                case nd.arg of
                  ArgArrayUpdate uR => do
                    checkRegionOwn fuel uR (MkOwnState [] [] [])
                    Right st
                  _ => Right st
              OpMemoDelay => do
                st1 <- consumeAllOwn fg nd.src st
                case nd.arg of
                  ArgMemoDelay _ mR => checkRegionOwn fuel mR (MkOwnState [] [] [])
                  _ => Right ()
                Right (addOwn uid st1)
              OpMemoForce =>
                case (nd.arg, nd.src) of
                  (ArgMemoForce MemoConsume _, [m]) => do
                    st1 <- consumeOwn fg m st
                    Right (if isManagedTy nd.ty then addOwn uid st1 else st1)
                  _ => Right (if isManagedTy nd.ty then addOwn uid st else st)
              OpExchange =>
                case nd.src of
                  [_, _, newV] => do
                    st1 <- consumeOwn fg newV st
                    Right (if isManagedTy nd.ty then addOwn uid st1 else st1)
                  _ => Right st
              OpStrConcat => Right (addOwn uid st)
              OpStrWrite =>
                case nd.src of
                  (b :: _) => do
                    st1 <- consumeOwn fg b st
                    Right (addOwn uid st1)
                  _ => Right st
              OpExtCall =>
                case nd.arg of
                  ArgExtSym sid _ =>
                    case lookupExtSym sid coreExtSyms of
                      Just sym => do
                        st1 <- consumeByModes (zip nd.src (map Builtin.snd sym.params)) st
                        Right (if isManagedTy nd.ty || isStrictlyLinearTy nd.ty then addOwn uid st1 else st1)
                      Nothing => Right st
                  _ => Right st
              OpCall =>
                case nd.arg of
                  ArgCall _ nm =>
                    case lookupFnSigByName nm sigs of
                      Just sig => do
                        st1 <- consumeByModes (zip nd.src (map Builtin.snd sig.params)) st
                        Right (if isManagedTy nd.ty || isStrictlyLinearTy nd.ty then addOwn uid st1 else st1)
                      Nothing => Right st
                  _ => Right st
              OpCast => Right (if nd.ty == TBig then addOwn uid st else st)
              _ => Right st

      stepStmts : Nat -> List UOpId -> OwnState -> Either OwnershipError OwnState
      stepStmts _ [] st = Right st
      stepStmts fuel (u :: us) st = do
        st1 <- stepStmt fuel u st
        stepStmts fuel us st1

      checkRegionOwn : Nat -> RegionId -> OwnState -> Either OwnershipError ()
      checkRegionOwn Z _ _ = Right ()
      checkRegionOwn (S fuel) rid stIn =
        case lookupRegion rid fg.regions of
          Nothing => Right ()
          Just rn => do
            let st0 = bindRegionParams rn.params stIn
            st1 <- stepStmts fuel rn.stmts st0
            checkTerm fuel rid rn.term st1

      checkTerm : Nat -> RegionId -> UOpId -> OwnState -> Either OwnershipError ()
      checkTerm fuel rid tid st =
        case lookupNode tid fg.nodes of
          Nothing => Right ()
          Just tn =>
            case tn.op of
              OpReturn => do
                stEnd <- case tn.src of
                  [v] => consumeOwn fg v st
                  _   => Right st
                case liveOwnedIds stEnd of
                  [] => Right ()
                  leaked => Left (ErrLeakAtTerminator leaked rid)
              OpTailCall =>
                case tn.arg of
                  ArgCall _ nm => do
                    stEnd <- case lookupFnSigByName nm sigs of
                      Just sig => consumeByModes (zip tn.src (map Builtin.snd sig.params)) st
                      Nothing  => consumeAllOwn fg tn.src st
                    case liveOwnedIds stEnd of
                      [] => Right ()
                      leaked => Left (ErrLeakAtTerminator leaked rid)
                  _ => Right ()
              OpSwitch =>
                case tn.arg of
                  ArgSwitch arms defR =>
                    checkArms fuel (map Builtin.snd arms ++ [defR]) st
                  _ => Right ()
              OpWait =>
                case tn.arg of
                  ArgWait resR canR => do
                    checkRegionOwn fuel resR st
                    checkRegionOwn fuel canR st
                  _ => Right ()
              OpJump =>
                case tn.arg of
                  ArgJump targetR =>
                    case lookupRegion targetR fg.regions of
                      Just trn =>
                        if trn.kind == RgnJoin then do
                          let paramModes = map (\p => case lookupNode p fg.nodes of
                                                        Just pn => case pn.arg of
                                                          ArgParamSlot _ m => m
                                                          _ => Owned
                                                        Nothing => Owned) trn.params
                          stAfterArgs <- consumeByModes (zip tn.src paramModes) st
                          checkRegionOwn fuel targetR stAfterArgs
                        else Right ()
                      Nothing => Right ()
                  _ => Right ()
              _ => Right ()
        where
          checkArms : Nat -> List RegionId -> OwnState -> Either OwnershipError ()
          checkArms _ [] _ = Right ()
          checkArms f (ar :: ars) s = do
            checkRegionOwn f ar s
            checkArms f ars s
