-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| CaseTree lowering: compile-time static dispatch, erased matches, Nat/IORes/IO
||| special cases, and runtime `OpSwitch` lowering.
module Front.Lower.Case

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Namespace
import Core.Name.Scoped
import Core.Normalise
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Term.Subst
import Core.Value
import Data.List
import Data.Maybe
import Front.Builder
import Front.Diag
import Front.Lower.Env
import Front.Lower.FnSig
import Front.Lower.Hooks
import Front.Lower.Refine
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Types
import Front.Prims.Arith
import Front.Prims.Hooks
import Front.Prims.Types
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

cmpEqZero : UOpId -> FnBuilder -> (UOpId, FnBuilder)
cmpEqZero cmp32 b0 =
  let (z32, b1) = emitConst (CBits W32 Signed 0) b0 in emitAlu AluEq TBool [cmp32, z32] b1

isLinearSTCon : Name -> Bool
isLinearSTCon nm = case (nameNS nm, splitLeaf nm) of
  ([b, a], Just (_, leaf)) => a.text == "Linear" && b.text == "ST" && leaf.text == "MkST"
  _                        => False

isSTCaseAlts : {auto c : Ref Ctxt Defs} -> List (CaseAlt' t vars) -> Core Bool
isSTCaseAlts (ConCase cname _ _ _ :: _) = isLinearSTCon <$> toFullNames cname
isSTCaseAlts _                          = pure False

bindCapLocal : LowerCallbacks -> FC -> LocalEnv vars -> RigCount -> Term vars -> Term vars ->
               FnBuilder -> LowerM (LocalVal, FnBuilder)
bindCapLocal cb fc lenv rig val ty b0 =
  if isErased rig then ok (VStatic (substStaticEnv lenv val), b0)
  else let closedTy = substStaticEnv lenv ty in
       bindL (isStaticDomain closedTy) $ \stat => do
         hasRt <- hasRuntimeArg lenv val
         if stat && not hasRt
           then (\sVal => Right (VStatic sVal, b0)) <$> normaliseTypeTerm (substStaticEnv lenv val)
           else if stat
             then let (cTm, caps) = abstractRuntimeLocals fc lenv val in ok (VStaticCap cTm caps, b0)
             else bindL (lowerTypeTerm fc closedTy) $ \vTy =>
                  bindL (cb.cbLowerExpr fc lenv val vTy b0) $ \(vUid, b1) =>
                  bindL (closMaskFor vTy closedTy) $ \vMask => ok (VRuntime vUid vTy vMask, b1)

lowerCapRtArgs : LowerCallbacks -> FC -> LocalEnv vars -> List (RtArg vars) -> FnBuilder ->
                 LowerM (List UOpId, FnBuilder)
lowerCapRtArgs _ _ _ [] b = ok ([], b)
lowerCapRtArgs cb fc lenv (RtVal u :: rest) b0 =
  bindL (lowerCapRtArgs cb fc lenv rest b0) $ \(us, b1) => ok (u :: us, b1)
lowerCapRtArgs cb fc lenv (RtExpr t ty :: rest) b0 =
  bindL (cb.cbLowerExpr fc lenv t ty b0) $ \(u, b1) =>
  bindL (lowerCapRtArgs cb fc lenv rest b1) $ \(us, b2) => ok (u :: us, b2)

bindCapPmArgs : (args : Scope) -> List ParamClass -> List UOpId -> LocalEnv args
bindCapPmArgs [] _ _ = LNil
bindCapPmArgs (_ :: ns) (PStatic s :: ps) rts = LCons (VStatic s) (bindCapPmArgs ns ps rts)
bindCapPmArgs (_ :: ns) (PStaticCap cTm cTys :: ps) rts =
  let (taken, rest) = splitAt (length cTys) rts
  in LCons (VStaticCap cTm (zip taken cTys)) (bindCapPmArgs ns ps rest)
bindCapPmArgs (_ :: ns) (PErased :: ps) rts = LCons VErased (bindCapPmArgs ns ps rts)
bindCapPmArgs (_ :: ns) (PRuntime t _ _ (Just sh) :: ps) (u :: us) = LCons (VRefined u t sh) (bindCapPmArgs ns ps us)
bindCapPmArgs (_ :: ns) (PRuntime t _ m Nothing :: ps) (u :: us) = LCons (VRuntime u t m) (bindCapPmArgs ns ps us)
bindCapPmArgs (_ :: ns) _ us = LCons VErased (bindCapPmArgs ns [] us)

classesToLocals : List ParamClass -> List UOpId -> List LocalVal
classesToLocals [] _ = []
classesToLocals (PStatic s :: ps) rts = VStatic s :: classesToLocals ps rts
classesToLocals (PStaticCap cTm cTys :: ps) rts =
  let (taken, rest) = splitAt (length cTys) rts
  in VStaticCap cTm (zip taken cTys) :: classesToLocals ps rest
classesToLocals (PErased :: ps) rts = VErased :: classesToLocals ps rts
classesToLocals (PRuntime t _ _ (Just sh) :: ps) (u :: us) = VRefined u t sh :: classesToLocals ps us
classesToLocals (PRuntime t _ m Nothing :: ps) (u :: us) = VRuntime u t m :: classesToLocals ps us
classesToLocals (_ :: ps) us = VErased :: classesToLocals ps us

setCapScope : {auto ls : Ref LSt LowerState} -> Bool -> Maybe FC -> Core ()
setCapScope inU uFc = do
  st <- get LSt
  put LSt ({ inUserCode := inU, userCallFc := uFc } st)

pushExtraArgs : {0 vs : Scope} -> FC -> LocalEnv vs -> Term vs -> List LocalVal ->
                ({0 ws : Scope} -> LocalEnv ws -> Term ws -> r) -> r
pushExtraArgs _ env body [] k = k env body
pushExtraArgs fc env body (v :: rest) k =
  let nm = MN (known Kx) 0 in
  pushExtraArgs {vs = nm :: vs} fc (LCons {x = nm} v env)
    (App fc (weaken body) (Local fc Nothing 0 First)) rest k

mutual
  lowerStaticCase : {0 t : Scoped} -> LowerCallbacks -> FC -> Bool -> Leaves t -> LocalEnv vars ->
                    ClosedTerm -> List (CaseAlt' t vars) -> LowerTarget -> FnBuilder ->
                    LowerM (Op, List UOpId, ArgPayload, FnBuilder)
  lowerStaticCase cb fc trusted leaf lenv staticTm alts tgt b0 = do
    defs <- get Ctxt
    val <- nfOpts withAll defs Env.empty staticTm
    go val alts
    where
      go : NF [] -> List (CaseAlt' t vars) -> Core (Either FrontErr (Op, List UOpId, ArgPayload, FnBuilder))
      go _ [] = ok (OpCrash, [], ArgCrash CrashNoClauseMatched (fcToLoc fc), b0)
      go v (alt :: rest) =
        case !(matchStaticAlt fc v alt) of
          Nothing   => go v rest
          Just vals => case alt of
            DefaultCase sc    => lowerTree cb fc trusted leaf lenv sc tgt b0
            ConstCase _ sc    => lowerTree cb fc trusted leaf lenv sc tgt b0
            ConCase _ _ cs sc => lowerTree cb fc trusted leaf (prependLocals cs vals lenv) sc tgt b0
            DelayCase _ _ sc  =>
              let env' = case vals of [qTy, qArg] => LCons qTy (LCons qArg lenv); _ => LCons VErased (LCons VErased lenv)
              in lowerTree cb fc trusted leaf env' sc tgt b0

  buildDefaultArm : {0 t : Scoped} -> LowerCallbacks -> FC -> Bool -> Leaves t -> LocalEnv vars ->
                    Maybe (CaseTree' t vars) -> LowerTarget -> FnBuilder ->
                    LowerM (RegionId, FnBuilder)
  buildDefaultArm cb fc trusted leaf lenv mDef tgt b0 =
    let (_, _, b1) = enterSubRegion RgnSwitchArm [] b0 in
    case mDef of
      Just defTree => bindL (lowerTree cb fc trusted leaf lenv defTree tgt b1) $ \(op, srcs, arg, b2) =>
                        ok (finishSubRegion op srcs arg b2)
      Nothing      => bindL (emitUnmatchedCrash fc b1) $ \(op, srcs, arg, b2) =>
                        ok (finishSubRegion op srcs arg b2)

  lowerNatCase : {0 t : Scoped} -> LowerCallbacks -> FC -> Bool -> Leaves t -> LocalEnv vars ->
                 UOpId -> Maybe ClosedTerm -> Term vars -> List (CaseAlt' t vars) -> Maybe (CaseTree' t vars) ->
                 LowerTarget -> FnBuilder -> LowerM (Op, List UOpId, ArgPayload, FnBuilder)
  lowerNatCase cb fc trusted leaf lenv scrutUid mShell scrutTyTerm alts mDef tgt b0 = do
    mShName <- case mShell of
      Nothing => pure Nothing
      Just sh => case fst (unwindApp sh) of
        Ref _ (DataCon _ _) dn => Just <$> toFullNames dn
        _                      => pure Nothing
    let innerPredShell : Maybe ClosedTerm
        innerPredShell = case mShell of
          Nothing => Nothing
          Just sh => case reverse (snd (unwindApp sh)) of
            (a :: _) => case fst (unwindApp a) of Ref _ (DataCon _ _) _ => Just a; _ => Nothing
            []       => Nothing
    let (zBig, b1)  = emitConst (CBig 0) b0
        (ord32, b2) = emitCoreExt symBigCmp [scrutUid, zBig] b1
        (isZ, b3)   = cmpEqZero ord32 b2
        (_, _, b4)  = enterSubRegion RgnSwitchArm [] b3
        zDead = maybe False (\n => case classifyDataCon n of Just DCS => True; Just DCFS => True; _ => False) mShName
        sDead = maybe False (\n => case classifyDataCon n of Just DCZ => True; Just DCFZ => True; _ => False) mShName
        deadArm : FnBuilder -> Core (Either FrontErr (Op, List UOpId, ArgPayload, FnBuilder))
        deadArm bx = ok (OpCrash, [], ArgCrash CrashPremiseFalse (fcToLoc fc), bx)
    bindL (if zDead then deadArm b4 else runBranch innerPredShell True alts b4) $ \(zOp, zS, zA, b5) =>
       let (zRgn, b6) = finishSubRegion zOp zS zA b5
           (_, _, b7) = enterSubRegion RgnSwitchArm [] b6
       in bindL (if sDead then deadArm b7 else runBranch innerPredShell False alts b7) $ \(sOp, sS, sA, b8) =>
          let (sRgn, b9) = finishSubRegion sOp sS sA b8
          in ok (OpSwitch, [isZ], ArgSwitch [(1, zRgn)] sRgn, b9)
    where
      runBranch : Maybe ClosedTerm -> Bool -> List (CaseAlt' t vars) -> FnBuilder ->
                  Core (Either FrontErr (Op, List UOpId, ArgPayload, FnBuilder))
      runBranch _ _ [] b = maybe (emitUnmatchedCrash fc b) (\def => lowerTree cb fc trusted leaf lenv def tgt b) mDef
      runBranch mInnerSh isZero (ConCase cn ctag cargs sc :: rs) b = do
        fullC <- toFullNames cn
        let dc = classifyDataCon fullC
            enterCtor : Bool -> List LocalVal -> FnBuilder -> Core (Either FrontErr (Op, List UOpId, ArgPayload, FnBuilder))
            enterCtor False vals bx = lowerTree cb fc trusted leaf (prependLocals cargs vals lenv) sc tgt bx
            enterCtor True vals bx = case !(refineEnvForCtor fc lenv scrutTyTerm fullC vals bx) of
              Nothing                 => ok (OpCrash, [], ArgCrash CrashPremiseFalse (fcToLoc fc), bx)
              Just (refEnv, vals', b') => lowerTree cb fc trusted leaf (prependLocals cargs vals' refEnv) sc tgt b'
        if isZero && (dc == Just DCZ || dc == Just DCFZ || ctag == 0)
          then enterCtor (dc == Just DCFZ) (replicate (length cargs) VErased) b
          else if not isZero && (dc == Just DCS || dc == Just DCFS || ctag == 1)
            then let (predU, ba) = emitRt rtBigPred [scrutUid] b
                     predV = maybe (vRt predU TBig) (VRefined predU TBig) mInnerSh
                 in enterCtor (dc == Just DCFS) (replicate (minus (length cargs) 1) VErased ++ [predV]) ba
            else runBranch mInnerSh isZero rs b
      runBranch mInnerSh isZero (_ :: rs) b = runBranch mInnerSh isZero rs b

  lowerNonScrutConstCases : {0 t : Scoped} -> LowerCallbacks -> FC -> Bool -> Leaves t -> LocalEnv vars ->
                            UOpId -> Ty -> List (Constant, CaseTree' t vars) ->
                            Maybe (CaseTree' t vars) -> LowerTarget -> FnBuilder ->
                            LowerM (Op, List UOpId, ArgPayload, FnBuilder)
  lowerNonScrutConstCases cb fc trusted leaf lenv _ _ [] mDef tgt b0 =
    maybe (emitUnmatchedCrash fc b0) (\def => lowerTree cb fc trusted leaf lenv def tgt b0) mDef
  lowerNonScrutConstCases cb fc trusted leaf lenv scrutUid scrutTy ((c, armTree) :: rest) mDef tgt b0 =
    case (scrutTy, c) of
      (TF64, Db _) => failE (refuse RefPrimitive fc "pattern matching on Double literals is not supported"
                               "compare Doubles with == or < instead of pattern matching")
      _ =>
        bindL (lowerConstant fc c b0) $ \(cUid, b1) =>
          let (eqBool, b2) = case scrutTy of
                TF64 => emitAlu AluFEq TBool [scrutUid, cUid] b1
                TStr => let (cmp32, ba) = emitRt rtStrCmp [scrutUid, cUid] b1 in cmpEqZero cmp32 ba
                TBig => let (cmp32, ba) = emitCoreExt symBigCmp [scrutUid, cUid] b1 in cmpEqZero cmp32 ba
                _    => emitAlu AluEq TBool [scrutUid, cUid] b1
              (_, _, b3) = enterSubRegion RgnSwitchArm [] b2
          in bindL (lowerTree cb fc trusted leaf lenv armTree tgt b3) $ \(mOp, mS, mA, b4) =>
             let (matchR, b5) = finishSubRegion mOp mS mA b4
                 (_, _, b6)   = enterSubRegion RgnSwitchArm [] b5
             in bindL (lowerNonScrutConstCases cb fc trusted leaf lenv scrutUid scrutTy rest mDef tgt b6) $ \(eOp, eS, eA, b7) =>
                let (elseR, b8) = finishSubRegion eOp eS eA b7
                in ok (OpSwitch, [eqBool], ArgSwitch [(1, matchR)] elseR, b8)

  lowerRuntimeCase : {0 t : Scoped} -> LowerCallbacks -> FC -> Bool -> Leaves t -> LocalEnv vars ->
                     Maybe Nat -> UOpId -> Ty -> Maybe ClosedTerm -> Term vars -> List (CaseAlt' t vars) -> LowerTarget -> FnBuilder ->
                     LowerM (Op, List UOpId, ArgPayload, FnBuilder)
  lowerRuntimeCase cb fc trusted leaf lenv mScrutIdx scrutUid scrutTy mShell scrutTyTerm alts tgt b0 =
    case alts of
      [DefaultCase sc]   => lowerTree cb fc trusted leaf lenv sc tgt b0
      [DelayCase _ _ sc] => do
        st <- get LSt
        let elemTy = case scrutTy of TMemo el => el; other => other
            (fUid, b1) = emitMemoForceStmt MemoShared (crashLoc st fc) elemTy scrutUid b0
        lowerTree cb fc trusted leaf (LCons VErased (LCons (vRt fUid elemTy) lenv)) sc tgt b1
      (ConCase cn _ cargs sc :: _) => do
        fullC <- toFullNames cn
        let firstTyArg : Bool -> Core LocalVal
            firstTyArg False = pure VErased
            firstTyArg True  = do
              nt <- normaliseHead (substStaticEnv lenv scrutTyTerm)
              pure $ case snd (unwindApp nt) of (aTm :: _) => VStatic aTm; [] => VErased
        case classifyDataCon fullC of
          Just DCMkIORes => do
            aVal <- firstTyArg (length cargs == 3)
            let vals = case cargs of
                         [_, _, _] => [aVal, vRt scrutUid scrutTy, VErased]
                         [_, _]    => [vRt scrutUid scrutTy, VErased]
                         [_]       => [vRt scrutUid scrutTy]
                         _         => replicate (length cargs) VErased
            lowerTree cb fc trusted leaf (prependLocals cargs vals lenv) sc tgt b0
          Just DCMkIO => do
            aVal <- firstTyArg (length cargs == 2)
            let vals = case cargs of
                         [_, _] => [aVal, vRt scrutUid scrutTy]
                         _      => replicate (minus (length cargs) 1) VErased ++ [vRt scrutUid scrutTy]
            lowerTree cb fc trusted leaf (prependLocals cargs vals lenv) sc tgt b0
          _ => dispatchByTy
      _ => dispatchByTy
    where
      mDef : Maybe (CaseTree' t vars)
      mDef = findDefault alts

      lowerBoolArms : List Integer -> List (CaseAlt' t vars) -> FnBuilder ->
                      Core (Either FrontErr (List (Integer, RegionId), FnBuilder))
      lowerBoolArms _ [] b = ok ([], b)
      lowerBoolArms seen (ConCase cn ctag cargs sc :: rs) b = do
        fullC <- toFullNames cn
        let key : Integer = if classifyDataCon fullC == Just DCTrue || ctag == 1 then 1 else 0
        if elem key seen then lowerBoolArms seen rs b
          else let (_, _, ba) = enterSubRegion RgnSwitchArm [] b
                   innerEnv   = prependLocals cargs (replicate (length cargs) VErased) lenv in
               bindL (lowerTree cb fc trusted leaf innerEnv sc tgt ba) $ \(op, srcs, arg, bb) =>
                 let (armR, bc) = finishSubRegion op srcs arg bb in
                 bindL (lowerBoolArms (key :: seen) rs bc) $ \(rest, bd) => ok ((key, armR) :: rest, bd)
      lowerBoolArms seen (_ :: rs) b = lowerBoolArms seen rs b

      shellCtorName : Core (Maybe Name)
      shellCtorName = case mShell of
        Nothing => pure Nothing
        Just sh => case fst (unwindApp sh) of
          Ref _ (DataCon _ _) dn => Just <$> toFullNames dn
          _                      => pure Nothing

      lowerSumArms : Nat -> SumInfo -> Maybe Name -> List Integer -> List (CaseAlt' t vars) -> FnBuilder ->
                     Core (Either FrontErr (List (Integer, RegionId), FnBuilder))
      lowerSumArms _ _ _ _ [] b = ok ([], b)
      lowerSumArms sid sinfo mShName seen (ConCase cn _ cargs sc :: rs) b = do
        fullC <- toFullNames cn
        case find (\ci => ci.ctorName == fullC) sinfo.ctors of
          Nothing => lowerSumArms sid sinfo mShName seen rs b
          Just ci =>
            let key : Integer = cast ci.ctorId in
            if elem key seen
              then lowerSumArms sid sinfo mShName seen rs b
              else if ci.isImpossible || maybe False (/= fullC) mShName
                then let (_, _, ba) = enterSubRegion RgnSwitchArm [] b
                         cause = if ci.isImpossible then CrashNoClauseMatched else CrashPremiseFalse
                         (armR, bd) = finishSubRegion OpCrash [] (ArgCrash cause (fcToLoc fc)) ba
                     in bindL (lowerSumArms sid sinfo mShName (key :: seen) rs bd) $ \(rest, be) => ok ((key, armR) :: rest, be)
                else do
                let (_, _, ba) = enterSubRegion RgnSwitchArm [] b
                    (fVals, bb) = bindConFields sid ci.ctorId scrutUid ci.erasedPos ci.fieldTys 0 ba
                case !(refineEnvForCtor fc lenv scrutTyTerm ci.ctorName fVals bb) of
                  Nothing =>
                    let (armR, bd) = finishSubRegion OpCrash [] (ArgCrash CrashPremiseFalse (fcToLoc fc)) bb
                    in bindL (lowerSumArms sid sinfo mShName (key :: seen) rs bd) $ \(rest, be) => ok ((key, armR) :: rest, be)
                  Just (refEnv, fVals', bb') => do
                    let ctorTerm = foldl (\a, _ => App fc a (Erased fc Placeholder))
                                     (Ref fc (DataCon (cast ci.ctorId) (length ci.erasedPos)) ci.ctorName) ci.erasedPos
                        refEnv1  = maybe refEnv (\sIdx => setLocalVal sIdx (VRefined scrutUid scrutTy ctorTerm) refEnv) mScrutIdx
                    if !(hasEmptyErasedWitness refEnv1)
                      then let (armR, bd) = finishSubRegion OpCrash [] (ArgCrash CrashPremiseFalse (fcToLoc fc)) bb'
                           in bindL (lowerSumArms sid sinfo mShName (key :: seen) rs bd) $ \(rest, be) => ok ((key, armR) :: rest, be)
                      else let innerEnv = prependLocals cargs (drop (minus (length fVals') (length cargs)) fVals') refEnv1
                           in bindL (lowerTree cb fc trusted leaf innerEnv sc tgt bb') $ \(op, srcs, arg, bc) =>
                              let (armR, bd) = finishSubRegion op srcs arg bc
                              in bindL (lowerSumArms sid sinfo mShName (key :: seen) rs bd) $ \(rest, be) => ok ((key, armR) :: rest, be)
      lowerSumArms sid sinfo mShName seen (_ :: rs) b = lowerSumArms sid sinfo mShName seen rs b

      lowerIntArms : List Integer -> List (CaseAlt' t vars) -> FnBuilder ->
                     Core (Either FrontErr (List (Integer, RegionId), FnBuilder))
      lowerIntArms _ [] b = ok ([], b)
      lowerIntArms seen (ConstCase c sc :: rs) b =
        case constToSwitchKey c of
          Nothing  => lowerIntArms seen rs b
          Just key => if elem key seen then lowerIntArms seen rs b
                      else let (_, _, ba) = enterSubRegion RgnSwitchArm [] b in
                           bindL (lowerTree cb fc trusted leaf lenv sc tgt ba) $ \(op, srcs, arg, bb) =>
                           let (armR, bc) = finishSubRegion op srcs arg bb
                           in bindL (lowerIntArms (key :: seen) rs bc) $ \(rest, bd) => ok ((key, armR) :: rest, bd)
      lowerIntArms seen (_ :: rs) b = lowerIntArms seen rs b

      dispatchUnionScalar : Nat -> SumInfo -> Ty -> String ->
                            Core (Either FrontErr (Op, List UOpId, ArgPayload, FnBuilder))
      dispatchUnionScalar sid sinfo innerTy label =
        case find (\ci => ci.fieldTys == [innerTy]) sinfo.ctors of
          Just uci => let (u, b1) = emitField sid uci.ctorId 0 innerTy scrutUid b0
                      in lowerRuntimeCase cb fc trusted leaf lenv Nothing u innerTy Nothing scrutTyTerm alts tgt b1
          Nothing  => failE (refuse RefUnsupported fc ("missing " ++ label ++ " arm in union sum#" ++ show sid) "report this issue")

      dispatchByTy : Core (Either FrontErr (Op, List UOpId, ArgPayload, FnBuilder))
      dispatchByTy = case scrutTy of
        TUnit => case alts of
          (ConCase _ _ cargs sc :: _) => lowerTree cb fc trusted leaf (prependLocals cargs (replicate (length cargs) VErased) lenv) sc tgt b0
          _ => maybe (emitUnmatchedCrash fc b0) (\sc => lowerTree cb fc trusted leaf lenv sc tgt b0) mDef
        TBool =>
          bindL (lowerBoolArms [] alts b0) $ \(arms, b1) =>
          bindL (buildDefaultArm cb fc trusted leaf lenv mDef tgt b1) $ \(defR, b2) =>
            ok (OpSwitch, [scrutUid], ArgSwitch arms defR, b2)
        TBig =>
          if hasConAlt alts
            then lowerNatCase cb fc trusted leaf lenv scrutUid mShell scrutTyTerm alts mDef tgt b0
          else let cArms = mapMaybe (\case ConstCase c sc => Just (c, sc); _ => Nothing) alts
               in lowerNonScrutConstCases cb fc trusted leaf lenv scrutUid scrutTy cArms mDef tgt b0
        TSum sid =>
          bindL (lookupSumInfo sid) $ \case
            Nothing    => failE (refuse RefUnsupported fc ("unknown sum#" ++ show sid ++ " in case") "report this issue")
            Just sinfo =>
              if sinfo.isUnion
                then case find (\case ConCase {} => True; _ => False) alts of
                  Just (ConCase cn ctag _ _) => do
                    fullC <- toFullNames cn
                    case classifyDataCon fullC of
                      Just DCMkUnit => case alts of
                        (ConCase _ _ cargs sc :: _) =>
                          lowerTree cb fc trusted leaf (prependLocals cargs (replicate (length cargs) VErased) lenv) sc tgt b0
                        _ => ok (OpCrash, [], ArgCrash CrashNoClauseMatched (fcToLoc fc), b0)
                      Just DCTrue  => dispatchUnionScalar sid sinfo TBool "Bool"
                      Just DCFalse => dispatchUnionScalar sid sinfo TBool "Bool"
                      Just DCZ     => dispatchUnionScalar sid sinfo TBig "Nat"
                      Just DCS     => dispatchUnionScalar sid sinfo TBig "Nat"
                      Just DCFZ    => dispatchUnionScalar sid sinfo TBig "Fin"
                      Just DCFS    => dispatchUnionScalar sid sinfo TBig "Fin"
                      _ => bindL (findUnionMemberForCtor fullC ctag sinfo.ctors) $ \case
                             Just (uci, innerSid) =>
                               let (u, b1) = emitField sid uci.ctorId 0 (TSum innerSid) scrutUid b0
                               in lowerRuntimeCase cb fc trusted leaf lenv Nothing u (TSum innerSid) Nothing scrutTyTerm alts tgt b1
                             Nothing => failE (refuse RefUnsupported fc ("missing ctor " ++ show fullC ++ " in union sum#" ++ show sid) "report this issue")
                  _ => maybe (ok (OpCrash, [], ArgCrash CrashNoClauseMatched (fcToLoc fc), b0))
                             (\sc => lowerTree cb fc trusted leaf lenv sc tgt b0) mDef
                else case (sinfo.ctors, alts) of
                  ([c0], ConCase _ _ cargs sc :: _) =>
                    if c0.isImpossible
                      then ok (OpCrash, [], ArgCrash CrashNoClauseMatched (fcToLoc fc), b0)
                      else do
                      let (fVals, b1) = bindConFields sid 0 scrutUid c0.erasedPos c0.fieldTys 0 b0
                      case !(refineEnvForCtor fc lenv scrutTyTerm c0.ctorName fVals b1) of
                        Nothing => ok (OpCrash, [], ArgCrash CrashPremiseFalse (fcToLoc fc), b1)
                        Just (refEnv, fVals', b1') =>
                          lowerTree cb fc trusted leaf (prependLocals cargs (drop (minus (length fVals') (length cargs)) fVals') refEnv) sc tgt b1'
                  _ => do
                    mSh <- shellCtorName
                    let (tagUid, b1) = emitTag scrutUid b0
                    bindL (lowerSumArms sid sinfo mSh [] alts b1) $ \(arms, b2) =>
                      bindL (buildDefaultArm cb fc trusted leaf lenv mDef tgt b2) $ \(defR, b3) =>
                        ok (OpSwitch, [tagUid], ArgSwitch arms defR, b3)
        _ =>
          if isScrutTyBool scrutTy
            then bindL (lowerIntArms [] alts b0) $ \(arms, b1) =>
                 bindL (buildDefaultArm cb fc trusted leaf lenv mDef tgt b1) $ \(defR, b2) =>
                   ok (OpSwitch, [scrutUid], ArgSwitch arms defR, b2)
            else let cArms = mapMaybe (\case ConstCase c sc => Just (c, sc); _ => Nothing) alts
                 in lowerNonScrutConstCases cb fc trusted leaf lenv scrutUid scrutTy cArms mDef tgt b0

  public export
  lowerTree : {0 t : Scoped} -> LowerCallbacks -> FC -> Bool -> Leaves t -> LocalEnv vars ->
              CaseTree' t vars -> LowerTarget -> FnBuilder ->
              LowerM (Op, List UOpId, ArgPayload, FnBuilder)
  lowerTree cb fc trusted leaf lenv (STerm _ rhs) tgt b0 = do
    tm <- leafTerm leaf rhs
    cb.cbLowerTail fc trusted lenv (replace {p = Term} (appendNilRightNeutral vars) tm) tgt b0
  lowerTree _ fc _ _ _ Unmatched _ b0 = emitUnmatchedCrash fc b0
  lowerTree _ fc _ _ _ Impossible _ b0 = do
    st <- get LSt
    ok (OpCrash, [], ArgCrash CrashPremiseFalse (crashLoc st fc), b0)
  lowerTree cb fc trusted leaf lenv (Case idx p scrutTyLeaf alts) tgt b0 =
    let scrutTyAct : Core (Term vars)
        scrutTyAct = do st0 <- leafTerm leaf scrutTyLeaf; pure (replace {p = Term} (appendNilRightNeutral vars) st0)
    in case lookupLocal idx lenv p of
      VStatic sTm => lowerStaticCase cb fc trusted leaf lenv sTm alts tgt b0
      VStaticCap capTm capVals => do
        allowSTUnfold <- isSTCaseAlts alts
        let matchCapTerm : {0 bvars : Scope} -> List Name -> LocalEnv bvars -> Term bvars -> FnBuilder ->
                           Core (Either FrontErr (Op, List UOpId, ArgPayload, FnBuilder))
            matchCapTerm seen bEnv bTm bx =
              let fallback : Core (Either FrontErr (Op, List UOpId, ArgPayload, FnBuilder))
                  fallback = do
                    st <- scrutTyAct
                    bindL (lowerTypeTerm fc (substStaticEnv lenv st)) $ \sTy =>
                      bindL (cb.cbLowerExpr fc bEnv bTm sTy bx) $ \(u, b1) =>
                        lowerRuntimeCase cb fc trusted leaf lenv Nothing u sTy Nothing st alts tgt b1
              in case bTm of
                As _ _ _ p                      => matchCapTerm seen bEnv p bx
                Erased _ (Dotted t)             => matchCapTerm seen bEnv t bx
                TForce _ _ (TDelay _ _ _ inner) => matchCapTerm seen bEnv inner bx
                Bind _ _ (Let _ rig val ty) sc  =>
                  if allowSTUnfold
                    then bindL (bindCapLocal cb fc bEnv rig val ty bx) $ \(lv, b1) =>
                           matchCapTerm seen (LCons lv bEnv) sc b1
                    else fallback
                Bind _ _ (PLet _ rig val ty) sc =>
                  if allowSTUnfold
                    then bindL (bindCapLocal cb fc bEnv rig val ty bx) $ \(lv, b1) =>
                           matchCapTerm seen (LCons lv bEnv) sc b1
                    else fallback
                _ =>
                  let (h, hArgs) = unwindApp bTm in
                  case h of
                    Ref _ (DataCon dtag _) dname => do
                      fullD <- toFullNames dname
                      let matchAlt : List (CaseAlt' t vars) -> Core (Either FrontErr (Op, List UOpId, ArgPayload, FnBuilder))
                          matchAlt [] = ok (OpCrash, [], ArgCrash CrashNoClauseMatched (fcToLoc fc), bx)
                          matchAlt (DefaultCase sc :: _) = lowerTree cb fc trusted leaf lenv sc tgt bx
                          matchAlt (ConCase cname ctag cargs sc :: rest) = do
                            fullC <- toFullNames cname
                            if fullD == fullC || dtag == ctag
                              then let fArgs = drop (minus (length hArgs) (length cargs)) hArgs
                                       fVals = map (\fa => let (ct, cs) = abstractRuntimeLocals fc bEnv fa
                                                           in if isNil cs then VStatic ct else VStaticCap ct cs) fArgs
                                   in lowerTree cb fc trusted leaf (prependLocals cargs fVals lenv) sc tgt bx
                              else matchAlt rest
                          matchAlt (_ :: rest) = matchAlt rest
                      matchAlt alts
                    Bind _ _ (Lam _ rig _ domTy) sc =>
                      case (allowSTUnfold, hArgs) of
                        (True, a :: as) =>
                          bindL (bindCapLocal cb fc bEnv rig a domTy bx) $ \(lv, b1) =>
                            matchCapTerm seen (LCons lv bEnv) (foldl (\acc, x => App fc acc x) sc (map weaken as)) b1
                        _ => fallback
                    Local _ _ bIdx bp =>
                      if not allowSTUnfold then fallback
                      else case lookupLocal bIdx bEnv bp of
                        VStatic sTm =>
                          let (sh, shArgs) = unwindApp sTm in
                          matchCapTerm seen bEnv
                            (foldl (\acc, x => App fc acc x) (weakenClosed bEnv sh) (map (weakenClosed bEnv) shArgs ++ hArgs)) bx
                        VStaticCap cTm cVals =>
                          peelCapLams bEnv (weakenClosed bEnv cTm) cVals hArgs $ \e', t', a' =>
                            matchCapTerm seen e' (foldl (\acc, x => App fc acc x) t' a') bx
                        _ => fallback
                    Ref rfc Func fn =>
                      if not allowSTUnfold || length seen >= 16 then fallback
                      else do
                        fullN <- toFullNames fn
                        if elem fullN seen || isJust (classifyKnownFn fullN)
                          then fallback
                          else do
                          defs <- get Ctxt
                          Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => fallback
                          case gdef.definition of
                            PMDef _ pmArgs pmBody =>
                              let ar = length pmArgs in
                              if length hArgs < ar then fallback
                              else
                                let (callArgs, extraArgs) = splitAt ar hArgs
                                    callFc = if rfc == EmptyFC then fc else rfc
                                in bindL (partitionCallArgs callFc ar gdef.type callArgs bEnv) $ \(sArgs, rtTerms, retT) =>
                                   bindL (classifyFnParams callFc ar gdef.type sArgs) $ \(pClasses, _) =>
                                   if length pClasses /= ar then fallback
                                   else
                                     let prepExtra : Core (Either FrontErr (Maybe (List ParamClass, List (RtArg bvars))))
                                         prepExtra =
                                           if isNil extraArgs then ok (Just ([], []))
                                           else bindL (partitionCallArgs callFc (length extraArgs) retT extraArgs bEnv) $ \(exS, exRt, _) =>
                                                bindL (classifyFnParams callFc (length extraArgs) retT exS) $ \(exC, _) =>
                                                  ok (if length exC == length extraArgs then Just (exC, exRt) else Nothing)
                                     in bindL prepExtra $ \case
                                          Nothing => fallback
                                          Just (exClasses, exRtTerms) =>
                                            bindL (lowerCapRtArgs cb callFc bEnv rtTerms bx) $ \(rtUids, bx1) =>
                                            bindL (lowerCapRtArgs cb callFc bEnv exRtTerms bx1) $ \(exUids, bx2) => do
                                              let extraVals = classesToLocals exClasses exUids
                                              st0 <- get LSt
                                              let prevInUser = st0.inUserCode
                                                  prevCallFc = st0.userCallFc
                                                  fnInUser   = isUserFC st0.userMods gdef.location
                                                  effUserFc  = if fnInUser then Nothing else if isUserFC st0.userMods callFc then Just callFc else prevCallFc
                                              setCapScope fnInUser effUserFc
                                              let cbUnfold : LowerCallbacks
                                                  cbUnfold = { cbLowerTail := \_, _, leafEnv, leafTm, _, bLeaf => do
                                                                 setCapScope @{ls} prevInUser prevCallFc
                                                                 r <- pushExtraArgs callFc leafEnv leafTm extraVals $ \appEnv, appTm =>
                                                                        matchCapTerm (fullN :: seen) appEnv appTm bLeaf
                                                                 setCapScope @{ls} fnInUser effUserFc
                                                                 pure r
                                                             } cb
                                              let bodyFc = if gdef.location == EmptyFC then callFc else gdef.location
                                              res <- walkTree pmBody (\pmLeaf, pmTree =>
                                                lowerTree cbUnfold bodyFc (isTrustedTotal gdef) pmLeaf
                                                          (bindCapPmArgs pmArgs pClasses rtUids) pmTree tgt bx2)
                                              setCapScope prevInUser prevCallFc
                                              pure res
                            _ => fallback
                    _ => fallback
        peelCapLams lenv (weakenClosed lenv capTm) capVals [] $ \extEnv, bodyTm, _ =>
          matchCapTerm [] extEnv bodyTm b0
      VErased =>
        let isLiveTree : {0 vs : Scope} -> CaseTree' t vs -> Bool
            isLiveTree Unmatched  = False
            isLiveTree Impossible = False
            isLiveTree _          = True
            isLiveAlt : CaseAlt' t vars -> Bool
            isLiveAlt (ConCase _ _ _ sc) = isLiveTree sc
            isLiveAlt (DelayCase _ _ sc) = isLiveTree sc
            isLiveAlt (ConstCase _ sc)   = isLiveTree sc
            isLiveAlt (DefaultCase sc)   = isLiveTree sc
            liveAlts = filter isLiveAlt alts
        in case find (\case ConCase {} => True; _ => False) liveAlts of
             Just (ConCase cn _ cargs sc) => do
               st <- scrutTyAct
               fullC <- toFullNames cn
               case !(refineEnvForCtor fc lenv st fullC [] b0) of
                 Nothing => ok (OpCrash, [], ArgCrash CrashPremiseFalse (fcToLoc fc), b0)
                 Just (refEnv, _, b1) =>
                   lowerTree cb fc trusted leaf (prependLocals cargs (replicate (length cargs) VErased) refEnv) sc tgt b1
             _ => case findDefault liveAlts of
                    Just sc => lowerTree cb fc trusted leaf lenv sc tgt b0
                    Nothing => if trusted then ok (OpUnreachable, [], ArgUnreachable True, b0)
                               else ok (OpCrash, [], ArgCrash CrashPremiseFalse (fcToLoc fc), b0)
      VRefined uid ty sh => scrutTyAct >>= \st => lowerRuntimeCase cb fc trusted leaf lenv (Just idx) uid ty (Just sh) st alts tgt b0
      v => case rtValOf v of
        Just (uid, ty) => scrutTyAct >>= \st => lowerRuntimeCase cb fc trusted leaf lenv (Just idx) uid ty Nothing st alts tgt b0
        Nothing        => emitUnmatchedCrash fc b0
