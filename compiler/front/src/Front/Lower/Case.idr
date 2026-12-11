-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| CaseTree lowering: compile-time static dispatch, erased matches, Nat/IORes/IO
||| special cases, and runtime `OpSwitch` lowering.
module Front.Lower.Case

import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Scoped
import Core.Normalise
import Core.TT.Primitive
import Core.TT.Term
import Core.Value
import Data.List
import Data.Maybe
import Front.Builder
import Front.Diag
import Front.Lower.Env
import Front.Lower.Hooks
import Front.Lower.Refine
import Front.Lower.State
import Front.Lower.SumType
import Front.Prims.Arith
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
        zDead = maybe False (\n => let s = show n in s == "Prelude.Types.S" || s == "Data.Fin.FS") mShName
        sDead = maybe False (\n => let s = show n in s == "Prelude.Types.Z" || s == "Data.Fin.FZ") mShName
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
        let sFull = show fullC
            matchZero = isZero && (sFull == "Prelude.Types.Z" || sFull == "Data.Fin.FZ" || ctag == 0)
            matchSucc = not isZero && (sFull == "Prelude.Types.S" || sFull == "Data.Fin.FS" || ctag == 1)
        if matchZero
          then let vals0 = replicate (length cargs) VErased in
               if sFull == "Data.Fin.FZ"
                 then case !(refineEnvForCtor fc lenv scrutTyTerm fullC vals0 b) of
                        Nothing => ok (OpCrash, [], ArgCrash CrashPremiseFalse (fcToLoc fc), b)
                        Just (refEnv, vals', b') =>
                          lowerTree cb fc trusted leaf (prependLocals cargs vals' refEnv) sc tgt b'
                 else lowerTree cb fc trusted leaf (prependLocals cargs vals0 lenv) sc tgt b
          else if matchSucc
            then let (predU, ba) = emitExtPair extBigPred TBig [scrutUid] b
                     predV = maybe (vRt predU TBig) (VRefined predU TBig) mInnerSh
                     vals0 = replicate (minus (length cargs) 1) VErased ++ [predV]
                 in if sFull == "Data.Fin.FS"
                      then case !(refineEnvForCtor fc lenv scrutTyTerm fullC vals0 ba) of
                             Nothing => ok (OpCrash, [], ArgCrash CrashPremiseFalse (fcToLoc fc), ba)
                             Just (refEnv, vals', ba') =>
                               lowerTree cb fc trusted leaf (prependLocals cargs vals' refEnv) sc tgt ba'
                      else lowerTree cb fc trusted leaf (prependLocals cargs vals0 lenv) sc tgt ba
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
                TStr => let (cmp32, ba) = emitExtPair extStrCmp (TInt W32 Signed) [scrutUid, cUid] b1 in cmpEqZero cmp32 ba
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
        case show fullC of
          "PrimIO.MkIORes" => do
            aVal <- case cargs of
                      [_, _, _] => do
                        nt <- normaliseHead (substStaticEnv lenv scrutTyTerm)
                        pure $ case snd (unwindApp nt) of (aTm :: _) => VStatic aTm; [] => VErased
                      _ => pure VErased
            let vals = case cargs of
                         [_, _, _] => [aVal, vRt scrutUid scrutTy, VErased]
                         [_, _]    => [vRt scrutUid scrutTy, VErased]
                         [_]       => [vRt scrutUid scrutTy]
                         _         => replicate (length cargs) VErased
            lowerTree cb fc trusted leaf (prependLocals cargs vals lenv) sc tgt b0
          "PrimIO.MkIO" => do
            aVal <- case cargs of
                      [_, _] => do
                        nt <- normaliseHead (substStaticEnv lenv scrutTyTerm)
                        pure $ case snd (unwindApp nt) of (aTm :: _) => VStatic aTm; [] => VErased
                      _ => pure VErased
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
        let key : Integer = if show fullC == "Prelude.Basics.True" || ctag == 1 then 1 else 0
        if elem key seen
          then lowerBoolArms seen rs b
          else let (_, _, ba) = enterSubRegion RgnSwitchArm [] b
                   innerEnv = prependLocals cargs (replicate (length cargs) VErased) lenv
             in bindL (lowerTree cb fc trusted leaf innerEnv sc tgt ba) $ \(op, srcs, arg, bb) =>
                let (armR, bc) = finishSubRegion op srcs arg bb
                in bindL (lowerBoolArms (key :: seen) rs bc) $ \(rest, bd) => ok ((key, armR) :: rest, bd)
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
                    case show fullC of
                      "Builtin.MkUnit" => case alts of
                        (ConCase _ _ cargs sc :: _) =>
                          lowerTree cb fc trusted leaf (prependLocals cargs (replicate (length cargs) VErased) lenv) sc tgt b0
                        _ => ok (OpCrash, [], ArgCrash CrashNoClauseMatched (fcToLoc fc), b0)
                      "Prelude.Basics.True"  => dispatchUnionScalar sid sinfo TBool "Bool"
                      "Prelude.Basics.False" => dispatchUnionScalar sid sinfo TBool "Bool"
                      "Prelude.Types.Z"      => dispatchUnionScalar sid sinfo TBig "Nat"
                      "Prelude.Types.S"      => dispatchUnionScalar sid sinfo TBig "Nat"
                      "Data.Fin.FZ"          => dispatchUnionScalar sid sinfo TBig "Fin"
                      "Data.Fin.FS"          => dispatchUnionScalar sid sinfo TBig "Fin"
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
      VStaticCap capTm capVals =>
        peelCapLams lenv (weakenClosed lenv capTm) capVals [] $ \extEnv, bodyTm, _ =>
          let (h, hArgs) = unwindApp bodyTm in
          case h of
            Ref _ (DataCon dtag _) dname => do
              fullD <- toFullNames dname
              let matchAlt : List (CaseAlt' t vars) -> Core (Either FrontErr (Op, List UOpId, ArgPayload, FnBuilder))
                  matchAlt [] = ok (OpCrash, [], ArgCrash CrashNoClauseMatched (fcToLoc fc), b0)
                  matchAlt (DefaultCase sc :: _) = lowerTree cb fc trusted leaf lenv sc tgt b0
                  matchAlt (ConCase cname ctag cargs sc :: rest) = do
                    fullC <- toFullNames cname
                    if fullD == fullC || dtag == ctag
                      then let fArgs = drop (minus (length hArgs) (length cargs)) hArgs
                               fVals = map (\fa => let (ct, cs) = abstractRuntimeLocals fc extEnv fa
                                                   in if isNil cs then VStatic ct else VStaticCap ct cs) fArgs
                           in lowerTree cb fc trusted leaf (prependLocals cargs fVals lenv) sc tgt b0
                      else matchAlt rest
                  matchAlt (_ :: rest) = matchAlt rest
              matchAlt alts
            _ => do
              st <- scrutTyAct
              bindL (lowerTypeTerm fc (substStaticEnv lenv st)) $ \sTy =>
                bindL (cb.cbLowerExpr fc extEnv bodyTm sTy b0) $ \(u, b1) =>
                  lowerRuntimeCase cb fc trusted leaf lenv Nothing u sTy Nothing st alts tgt b1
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
