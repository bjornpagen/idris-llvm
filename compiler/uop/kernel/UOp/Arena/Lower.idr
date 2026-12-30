-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Lower intrinsically typed regions into flat function graphs.
module UOp.Arena.Lower

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Data.Vect
import public UOp.Arena.Builder
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Proofs.Alu
import UOp.Typed
import UOp.Types

%default total

public export
scheduledResult : (UOpId, BuildState) -> (UOpId, Bool, BuildState)
scheduledResult (u, next) = (u, True, next)

public export
lowerBinding : RegionId -> Env ctx UOpId -> Binding tenv ctx gctx t -> BuildState -> (UOpId, Bool, BuildState)
lowerBinding r _ (EConst c) st =
  emitConsed r (PKConst c) st
lowerBinding r env (EAluUnary op v resTy {tyOk}) st =
  let u = lookupVar env v
  in emitConsed r (PKAlu op resTy [u] {size = typedArity (ATUnary tyOk)}) st
lowerBinding r env (EAluBin op v1 v2 resTy {tyOk}) st =
  let u1 = lookupVar env v1
      u2 = lookupVar env v2
  in emitConsed r (PKAlu op resTy [u1, u2] {size = typedArity (ATBin tyOk)}) st
lowerBinding r env (EAluDiv op a v1 v2 {tyOk}) st =
  let u1 = lookupVar env v1
      u2 = lookupVar env v2
  in emitConsed r (PKAlu op a [u1, u2] {size = typedArity (ATDiv tyOk)}) st
lowerBinding r env (EAluTernary op v1 v2 v3 resTy {tyOk}) st =
  let u1 = lookupVar env v1
      u2 = lookupVar env v2
      u3 = lookupVar env v3
  in emitConsed r (PKAlu op resTy [u1, u2, u3] {size = typedArity (ATTernary tyOk)}) st
lowerBinding r env (ECast cop v ty) st with (decideBool (scalarCast cop ty))
  _ | IsTrue scalar = emitConsed r (PKCast cop ty (lookupVar env v) {scalar}) st
  _ | IsFalse _ = scheduledResult (allocNode ty r [lookupVar env v] (InstCast cop) st)
lowerBinding r env (EWhere a c t f) st with (decideBool (isManagedTy a))
  _ | IsTrue _ = scheduledResult (allocNode a r [lookupVar env c, lookupVar env t, lookupVar env f] InstWhere st)
  _ | IsFalse managed = emitConsed r (PKWhere a (lookupVar env c) (lookupVar env t) (lookupVar env f) {scalar = managed}) st
lowerBinding r env (EFieldVal sid cid fidx fty v) st =
  let u = lookupVar env v
  in scheduledResult (allocNode fty r [u] (InstField sid cid fidx) st)
lowerBinding r env (ETag v) st =
  let u = lookupVar env v
  in scheduledResult (allocNode (TInt W32 Unsigned) r [u] InstTag st)
lowerBinding r env (EArrayIndex a arr idxs) st =
  let ua = lookupVar env arr
      us = lookupVectVars env idxs
  in scheduledResult (allocNode a r (ua :: us) InstArrayIndex st)
lowerBinding r env (EArrayView a arr outRank off exts strs) st =
  scheduledResult (allocNode (TArray outRank a) r (lookupVar env arr :: lookupVar env off ::
    (lookupVectVars env exts ++ lookupVectVars env strs)) (InstArrayView outRank)
    {arity = cong S (cong S (viewCount env exts strs))} st)

public export
allocParamsEnv : (ps : List (Ty, OwnershipMode)) -> BuildState ->
                 (List BlockArg, Env (map Builtin.fst ps) UOpId, BuildState)
allocParamsEnv [] st = ([], ENil, st)
allocParamsEnv ((t, m) :: rest) st =
  let u = st.nextNode
      (us, envRest, st2) = allocParamsEnv rest (bumpNextNode st)
  in (MkBlockArg u t m :: us, ECons u envRest, st2)

public export
allocUniform : OwnershipMode -> (ts : List Ty) -> BuildState ->
               (List BlockArg, Env ts UOpId, BuildState)
allocUniform _ [] st = ([], ENil, st)
allocUniform m (t :: ts) st =
  let u = st.nextNode
      (us, envRest, st2) = allocUniform m ts (bumpNextNode st)
  in (MkBlockArg u t m :: us, ECons u envRest, st2)

mutual
  public export
  lowerRegionBody : RegionId -> Env joins RegionId -> Env loops RegionId -> Env ctx UOpId ->
                    List SpineItem -> Region tenv sigs cenv ph joins loops ctx gctx retT ->
                    BuildState -> (List SpineItem, UOpId, BuildState)
  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SLet e k) st =
    let (u, scheduled, st1) = lowerBinding r vEnv e st
        stmtsRev' = if scheduled then Execute u :: stmtsRev else stmtsRev
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) stmtsRev' k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SGuard g cause loc t ts v extras body {ok}) st =
    let (u, st1) = allocNode t r (lookupVar vEnv v :: lookupAllVars vEnv extras) (InstGuard g cause loc)
                              {arity = guardOperands vEnv extras ok} st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) body st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SJoin jParams jBody cont) st =
    let (jr, st1) = buildSubRegionSpecs (Just r) RgnJoin jEnv lEnv vEnv jParams jBody st
    in lowerRegionBody r (ECons jr jEnv) lEnv vEnv (Declare jr :: stmtsRev) cont st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SLoop lParams inits body) st =
    let lr = st.nextRgn
        st0 = enterRegionState st
        (pIds, pEnv, st1) = allocParamsEnv lParams st0
        (bStmts, bTerm, st2) = lowerRegionBody lr jEnv (ECons lr lEnv) (appendEnv pEnv vEnv) [] body st1
        rNode = regionFromSpine lr (Just r) RgnLoop pIds bStmts bTerm
        st3 = finishRegionRestoreScopes st.scopes rNode st2
        initIds = lookupAllVars vEnv inits
        (termId, st5) = allocNode TUnit r initIds (InstJump lr) st3
    in (reverse (Declare lr :: stmtsRev), termId, st5)

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SCall {sig} _ args k) st =
    let us = lookupAllVars vEnv args
        (u, st1) = allocNode sig.retTy r us (InstCall sig.fnId) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SExtCall sym args k) st =
    let us = lookupAllVars vEnv args
        (u, st1) = allocNode (builtinExtSym sym).ret r us (InstExtCall (BuiltinCall sym)) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SCon sid cid _ finits k) st =
    let us = lookupFieldInits vEnv finits
        hmask = holeMaskOf finits
        (u, st1) = allocNode (TSum sid) r us (InstCon sid cid (formation hmask)) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SHoleRoot hty k) st =
    let (u, st1) = allocNode (THolePtr hty) r [] (InstHole HoleRoot) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SHoleField _ _ fidx hty cell k) st =
    let uc = lookupVar vEnv cell
        (u, st1) = allocNode (THolePtr hty) r [uc] (InstHole (HoleField fidx)) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SHoleFill hp val k) st =
    let uh = lookupVar vEnv hp
        uv = lookupVar vEnv val
        (u, st1) = allocNode TUnit r [uh, uv] (InstHole HoleFill) st
    in lowerRegionBody r jEnv lEnv vEnv (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SHoleTake a hp k) st =
    let uh = lookupVar vEnv hp
        (u, st1) = allocNode a r [uh] (InstHole HoleTake) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SLambda cid capTys argPs _ caps body k) st =
    let capIds = lookupAllVars vEnv caps
        lamR = st.nextRgn
        st0 = enterIsolatedRegionState st
        (pIds, pEnv, st1) = allocParamsEnv (argPs ++ map (\t => (t, Owned)) capTys) st0
        (bStmts, bTerm, st2) = lowerRegionBody lamR ENil ENil pEnv [] body st1
        rNode = regionFromSpine lamR (Just r) RgnLambda pIds bStmts bTerm
        st3 = finishRegionRestoreScopes st.scopes rNode st2
        (u, st4) = allocNode (TClosure cid) r capIds (InstLambda cid lamR) st3
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st4

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SApply clos _ resTy args k) st =
    let uc = lookupVar vEnv clos
        us = lookupAllVars vEnv args
        (u, st1) = allocNode resTy r (uc :: us) InstApply st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SMemoDelay resTy isCaf capTys caps body k) st =
    let capIds = lookupAllVars vEnv caps
        memoR = st.nextRgn
        st0 = enterIsolatedRegionState st
        (pIds, pEnv, st1) = allocUniform Owned capTys st0
        (bStmts, bTerm, st2) = lowerRegionBody memoR ENil ENil pEnv [] body st1
        rNode = regionFromSpine memoR (Just r) RgnMemo pIds bStmts bTerm
        st3 = finishRegionRestoreScopes st.scopes rNode st2
        (u, st4) = allocNode (TMemo resTy) r capIds (InstMemoDelay isCaf memoR) st3
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st4

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SMemoForce loc a thunk k) st =
    let ut = lookupVar vEnv thunk
        (u, st1) = allocNode a r [ut] (InstMemoForce loc) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SArrayBuild {rank} result exts body k) st =
    let bR = st.nextRgn
        st0 = enterRegionState st
        (pIds, pEnv, st1) = allocUniform Borrow (repeatTy rank (TInt W64 Signed)) st0
        (bStmts, bTerm, st2) = lowerRegionBody bR ENil ENil (appendEnv pEnv vEnv) [] body st1
        rNode = regionFromSpine bR (Just r) RgnArrayBody pIds bStmts bTerm
        st3 = finishRegionRestoreScopes st.scopes rNode st2
        (u, st4) = allocNode result r (lookupVectVars vEnv exts) (InstArrayBuild rank bR)
                              {arity = extentCount vEnv exts} st3
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st4

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SRange axis ext body k) st =
    let ue = lookupVar vEnv ext
        (bR, st1) = buildSubRegionSpecs (Just r) RgnRangeBody ENil ENil vEnv [(TInt W64 Signed, Borrow)] body st
        (u, st2) = allocNode TUnit r [ue] (InstRange axis bR) st1
    in lowerRegionBody r jEnv lEnv vEnv (Execute u :: stmtsRev) k st2

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SReduce step arithmetic ext initV body k) st =
    let ue = lookupVar vEnv ext
        ui = lookupVar vEnv initV
        (bR, st1) = buildSubRegionSpecs (Just r) RgnReduceBody ENil ENil vEnv [(TInt W64 Signed, Borrow)] body st
        (u, st2) = allocNode step.stateTy r [ue, ui] (InstReduce step arithmetic bR) st1
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st2

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SSync sc k) st =
    let (u, st1) = allocNode TUnit r [] (InstSync sc) st
    in lowerRegionBody r jEnv lEnv vEnv (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SAlloc kind cnt resTy k {valid}) st =
    let (u, st1) = allocNode resTy r (lookupAllVars vEnv cnt) (InstAlloc kind)
                     {arity = allocOperands vEnv cnt valid} st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SLoad t args k) st =
    let (u, st1) = allocNode t r (lookupAllVars vEnv args) InstLoad st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SStore args k) st =
    let (u, st1) = allocNode TUnit r (lookupAllVars vEnv args) InstStore st
    in lowerRegionBody r jEnv lEnv vEnv (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SExchange sc ch t args k) st =
    let (u, st1) = allocNode t r (lookupAllVars vEnv args) (InstExchange sc ch) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SArrayUpdate a buf idx upd k) st =
    let ub = lookupVar vEnv buf
        ui = lookupVar vEnv idx
        uR = st.nextRgn
        st0 = enterIsolatedRegionState st
        (pIds, pEnv, st1) = allocUniform Owned [a] st0
        (bStmts, bTerm, st2) = lowerRegionBody uR ENil ENil pEnv [] upd st1
        rNode = regionFromSpine uR (Just r) RgnUpdateBody pIds bStmts bTerm
        st3 = finishRegionRestoreScopes st.scopes rNode st2
        (u, st4) = allocNode TUnit r [ub, ui] (InstArrayUpdate uR) st3
    in lowerRegionBody r jEnv lEnv vEnv (Execute u :: stmtsRev) k st4

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SShuffle mode valTy vv vl k) st =
    let uv = lookupVar vEnv vv
        ul = lookupVar vEnv vl
        (u, st1) = allocNode valTy r [uv, ul] (InstShuffle mode) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SDup v k) st =
    let uv = lookupVar vEnv v
        (u, st1) = allocNode TUnit r [uv] InstDup st
    in lowerRegionBody r jEnv lEnv vEnv (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SDrop dk v k) st =
    let uv = lookupVar vEnv v
        (u, st1) = allocNode TUnit r [uv] (InstDrop dk) st
    in lowerRegionBody r jEnv lEnv vEnv (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SIsUnique v k) st =
    let uv = lookupVar vEnv v
        (u, st1) = allocNode TBool r [uv] InstIsUnique st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SReset cell k) st =
    let uc = lookupVar vEnv cell
        (u, st1) = allocNode TReuseTok r [uc] (InstReset ReleaseFields) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SReuse tok sid cid _ fields k) st =
    let ut = lookupVar vEnv tok
        us = lookupReuseInits vEnv fields
        mask = reuseMaskOf fields
        (u, st1) = allocNode (TSum sid) r (ut :: us) (InstReuse sid cid (TryReuse mask)) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SFrameOp fk bytesOrOff resTy args k {valid}) st =
    let (u, st1) = allocNode resTy r (lookupAllVars vEnv args) (InstFrameOp fk bytesOrOff)
                              {arity = frameOperands vEnv args valid} st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  -- Terminators
  lowerRegionBody r _ _ vEnv stmtsRev (TReturn v) st =
    let uv = lookupVar vEnv v
        (u, st1) = allocNode TUnit r [uv] InstReturn st
    in (reverse stmtsRev, u, st1)

  lowerRegionBody r jEnv _ vEnv stmtsRev (TJumpJoin jv args) st =
    let jr = lookupJoin jEnv jv
        us = lookupAllVars vEnv args
        (u, st1) = allocNode TUnit r us (InstJump jr) st
    in (reverse stmtsRev, u, st1)

  lowerRegionBody r _ lEnv vEnv stmtsRev (TJumpLoop lv args) st =
    let lr = lookupLoop lEnv lv
        us = lookupAllVars vEnv args
        (u, st1) = allocNode TUnit r us (InstJump lr) st
    in (reverse stmtsRev, u, st1)

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (TSwitch scrut arms defArm) st =
    let us = lookupVar vEnv scrut
        (armPairs, st1) = lowerArms r jEnv lEnv vEnv arms st
        (defRgn, st2) = buildSubRegionSpecs (Just r) RgnSwitchArm jEnv lEnv vEnv [] defArm st1
        (u, st3) = allocNode TUnit r [us] (InstSwitch armPairs defRgn) st2
    in (reverse stmtsRev, u, st3)

  lowerRegionBody r _ _ vEnv stmtsRev (TTailCall {sig} _ args) st =
    let us = lookupAllVars vEnv args
        (u, st1) = allocNode TUnit r us (InstTailCall sig.fnId) st
    in (reverse stmtsRev, u, st1)

  lowerRegionBody r _ _ vEnv stmtsRev (TCrash cause loc args) st =
    let us = lookupAllVars vEnv args
        (u, st1) = allocNode TUnit r us (InstCrash cause loc) st
    in (reverse stmtsRev, u, st1)

  public export
  lowerArms : RegionId -> Env joins RegionId -> Env loops RegionId -> Env ctx UOpId ->
              List (Integer, Region tenv sigs cenv ph joins loops ctx gctx retT) ->
              BuildState -> (List (Integer, RegionId), BuildState)
  lowerArms _ _ _ _ [] st = ([], st)
  lowerArms r jEnv lEnv vEnv ((k, arm) :: rest) st =
    let (ar, st1) = buildSubRegionSpecs (Just r) RgnSwitchArm jEnv lEnv vEnv [] arm st
        (ps, st2) = lowerArms r jEnv lEnv vEnv rest st1
    in ((k, ar) :: ps, st2)

  public export
  buildSubRegionSpecs : Maybe RegionId -> RegionKind -> Env joins RegionId -> Env loops RegionId ->
                        Env ctx UOpId -> (pSpecs : List (Ty, OwnershipMode)) ->
                        {0 bodyGctx : FactCtx (map Builtin.fst pSpecs ++ ctx)} ->
                        Region tenv sigs cenv ph joins loops (map Builtin.fst pSpecs ++ ctx) bodyGctx retT ->
                        BuildState -> (RegionId, BuildState)
  buildSubRegionSpecs parentRgn kind jEnv lEnv outerEnv pSpecs body st =
    let rid = st.nextRgn
        st0 = enterRegionState st
        (pIds, pEnv, st1) = allocParamsEnv pSpecs st0
        (bStmts, bTerm, st2) = lowerRegionBody rid jEnv lEnv (appendEnv pEnv outerEnv) [] body st1
        rNode = regionFromSpine rid parentRgn kind pIds bStmts bTerm
        st3 = finishRegionRestoreScopes st.scopes rNode st2
    in (rid, st3)

||| Lower an intrinsically typed function to the flat arena with scoped hash-consing.
public export
lowerToArena : TypedFn tenv sigs cenv ph -> FnGraph
lowerToArena fn =
  let st0 = enterRegionState initBuild
      (pIds, pEnv, st1) = allocParamsEnv fn.params st0
      (bStmts, bTerm, st2) = lowerRegionBody rootId ENil ENil pEnv [] fn.body st1
      rNode = regionFromSpine rootId Nothing RgnFnBody pIds bStmts bTerm
      st3 = finishRegionState rNode st2
  in MkFnGraph fn.fnId fn.fnName fn.retTy rootId (reverse st3.nodesRev) (reverse st3.rgnsRev)
