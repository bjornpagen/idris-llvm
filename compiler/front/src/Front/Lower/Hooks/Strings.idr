-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| String bulk operations (fastConcat, fastPack, fastUnpack) and Nat arithmetic hooks.
module Front.Lower.Hooks.Strings

import Core.Context
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Ident
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Data.DPair
import Data.List
import Data.Maybe
import Data.Vect
import Decidable.Equality
import Front.Builder
import Front.Diag
import Front.Lower.Env
import Front.Lower.FnSig
import Front.Lower.Hooks.Util
import Front.Lower.State
import Front.Lower.SumType
import Front.Prims.Arith
import Front.Prims.Hooks
import Front.Prims.Types
import Libraries.Data.IntMap
import Libraries.Data.StringMap
import System.File
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

verifyRecipe : (info : FnInfo) -> (recipe : SynthRecipe) ->
               Either FrontErr (Subset BuiltBody (\b => (end : RegionEnd ** (buildSynthRecipe recipe (bodyInfo b) = Right end, finishRoot end = Right b))))
verifyRecipe info recipe with (buildSynthRecipe recipe info) proof built
  _ | Left err = Left err
  _ | Right end = case finishRootProofE end of
    Left err => Left err
    Right (Element body sealed) => case decEqFnInfo (bodyInfo body) info of
      No _ => Left (ErrInternal info.mangledName Misfit)
      Yes infoEq => Right (Element body (end ** (rewrite infoEq in built, sealed)))

-- Smaller, single-source synth helper registration backed by `Front.Builder.buildSynthRecipe`.
export
ensureRecipeFn : {0 world : CheckedWorld} -> {0 n : Nat} -> String -> String -> Vect n (Ty, OwnershipMode) -> Ty ->
                 SynthRecipe -> LowerM {world} FnInfo
ensureRecipeFn key stem params retTy recipe = do
  st <- get LSt
  case StringMap.lookup key st.fnMap of
    Just (SpecResolved info) => ok info
    Just (SpecPending info)  => ok info
    Just (SpecRejected err)  => failE err
    Nothing => do
      info <- newFn ("idr___" ++ stem) (toList params) retTy
      update LSt { fnMap $= StringMap.insert key (SpecPending info) }
      buildAndInstall key info recipe
  where
    rejectRecipe : String -> FrontErr -> Core (Either FrontErr FnInfo)
    rejectRecipe k err = do
      update LSt { fnMap $= StringMap.insert k (SpecRejected err) }
      failE err

    buildAndInstall : String -> FnInfo -> SynthRecipe -> Core (Either FrontErr FnInfo)
    buildAndInstall k info recipe = case verifyRecipe info recipe of
      Left err => rejectRecipe k err
      Right (Element body prf) => do
        st' <- get LSt
        let 0 acc : SupportBody world body
            acc = case prf of (_ ** (built, sealed)) => DerivedSynth recipe built sealed
        st'.installSupport body acc
        update LSt { fnMap $= StringMap.insert k (SpecResolved info) }
        ok info

checkBoolTrue : (b : Bool) -> Maybe (b = True)
checkBoolTrue True  = Just Refl
checkBoolTrue False = Nothing

ensureFinRecipeFn : {0 world : CheckedWorld} -> {0 n : Nat} ->
                    String -> String -> (params : Vect n (Ty, OwnershipMode)) -> (retTy : Ty) ->
                    (recipe : SynthRecipe) ->
                    LowerM {world} (Subset FnInfo (\info => (SynthFn world recipe info, info.paramTys = toList params, info.retTy = retTy)))
ensureFinRecipeFn key stem params retTy recipe = do
  st <- get LSt
  case StringMap.lookup key st.synthFinMap of
    Just (Left err) => failE err
    Just (Right (MkSealedSynth cachedRecipe info sf)) =>
      case (checkEqFinRecipe cachedRecipe recipe, decEqParams info.paramTys (toList params), decEqTy info.retTy retTy) of
        (Just rEq, Yes pEq, Yes retEq) => ok (Element info (replace {p = \r => SynthFn world r info} rEq sf, pEq, retEq))
        _ => failE (ErrInternal info.mangledName Misfit)
    Nothing => do
      info <- newFn ("idr___" ++ stem) (toList params) retTy
      case verifyRecipe info recipe of
        Left err => do
          update LSt { synthFinMap $= StringMap.insert key (Left err) }
          failE err
        Right (Element body prf) => case (decEqFnInfo (bodyInfo body) info, decEqParams info.paramTys (toList params), decEqTy info.retTy retTy) of
          (Yes infoEq, Yes pEq, Yes retEq) => do
            st' <- get LSt
            let 0 sealedPair : (SynthFn world recipe (bodyInfo body), SupportBody world body)
                sealedPair = case prf of (_ ** (built, sealed)) => sealSynthRecipeFn {w = world} recipe body built sealed
            let 0 sf : SynthFn world recipe info
                sf = replace {p = \v => SynthFn world recipe v} infoEq (Builtin.fst sealedPair)
            st'.installSupport body (Builtin.snd sealedPair)
            update LSt { synthFinMap $= StringMap.insert key (Right (MkSealedSynth recipe info sf)) }
            ok (Element info (sf, pEq, retEq))
          _ => do
            let err = ErrInternal info.mangledName Misfit
            update LSt { synthFinMap $= StringMap.insert key (Left err) }
            failE err

needCtor : Loc -> Nat -> Nat -> LowerM CtorInfo
needCtor loc sid cid = get LSt >>= \st => pure (requireCtorReg loc st.sumReg sid cid)

ensureListToStrFn : Loc -> Nat -> Ty -> LowerM FnInfo
ensureListToStrFn loc listSid elemTy =
  bindL (needCtor loc listSid 0) $ \cNil =>
  bindL (needCtor loc listSid 1) $ \cCons =>
    ensureRecipeFn ("__idr_list_to_str[" ++ show listSid ++ "," ++ show elemTy ++ "]") "list_to_str"
      [(TSum listSid, Owned), (TBuilder, Owned)] TStr (RListToStr loc cNil cCons)

||| O(N) forward UTF-8 string unpacker lowered to a zero-stack TRMC destination loop.
ensureStrUnpackFn : Loc -> Nat -> LowerM FnInfo
ensureStrUnpackFn loc listSid =
  bindL (needCtor loc listSid 0) $ \cNil =>
  bindL (needCtor loc listSid 1) $ \cCons =>
    ensureRecipeFn ("__idr_str_unpack[" ++ show listSid ++ "]") "str_unpack"
      [(TStr, Borrow), (ti64, Owned), (ti64, Owned)] (TSum listSid) (RStrUnpack loc cNil cCons)

||| Zero-allocation O(prefix bytes) UTF-8 prefix predicate lowered to a tail loop.
ensureStrIsPrefixLoopFn : Loc -> LowerM FnInfo
ensureStrIsPrefixLoopFn loc =
  ensureRecipeFn "__idr_str_is_prefix_go" "str_is_prefix_go"
    [(TStr, Borrow), (TStr, Borrow), (ti64, Owned), (ti64, Owned)] TBool (RStrIsPrefixLoop loc)

ensureStrIsPrefixFn : Loc -> LowerM FnInfo
ensureStrIsPrefixFn loc =
  bindL (ensureStrIsPrefixLoopFn loc) $ \loopInfo =>
    ensureRecipeFn "__idr_str_is_prefix" "str_is_prefix"
      [(TStr, Borrow), (TStr, Borrow)] TBool (RStrIsPrefix loc loopInfo)

||| Total bounds-checked scalar lookup lowering `Linear.String.Iterator.strCharAt`
||| directly to `idris_rt_str_index` without intermediate substring allocation.
ensureStrCharAtFn : Loc -> LowerM FnInfo
ensureStrCharAtFn loc =
  ensureRecipeFn "__idr_str_char_at" "str_char_at"
    [(TStr, Borrow), (ti64, Owned)] TChar (RStrCharAt loc)

ensureNamedSum : FC -> List String -> String -> List ClosedTerm -> LowerM Nat
ensureNamedSum fc nsParts nm args = do ns <- mkNS nsParts; idn <- intern nm; ensureSum fc (NS ns (UN (Basic idn))) args

lowerTwo : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> Ty -> Ty -> LocalEnv vars -> List (Term vars) -> FnBuilder ->
           (UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)) -> LowerM {world} (UOpId, FnBuilder)
lowerTwo cb fc aTy bTy lenv (aTm :: bTm :: _) b0 f =
  bindL (lowerExprU cb fc lenv aTm aTy b0) $ \(aU, b1) => bindL (lowerExprU cb fc lenv bTm bTy b1) $ \(bU, b2) => pure (f aU bU b2)
lowerTwo _ fc _ _ _ _ _ _ = failE (refuse RefPrimitive fc "binary primitive expects 2 arguments" "apply to 2 arguments")

lowerListToStr : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> PrimType -> Ty -> Term vars -> LocalEnv vars -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerListToStr cb fc pt elemTy xsTm lenv b0 =
  bindL (ensureNamedSum fc ["Prelude", "Basics"] "List" [PrimVal fc (PrT pt)]) $ \lsid =>
  bindL (lowerExprU cb fc lenv xsTm (TSum lsid) b0) $ \(xsU, b1) => bindL (ensureListToStrFn (fcToLoc fc) lsid elemTy) $ \info =>
    let (bld0, b2) = emitBuilder b1 in pure (emitCall (fcToLoc fc) info [xsU, bld0] b2)

public export
lowerStrNatHook : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> StrNatHook -> List (Term vars) ->
                  LocalEnv vars -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerStrNatHook cb fc StrByteLen (sTm :: _) lenv _ b0 =
  bindL (lowerExprU cb fc lenv sTm TStr b0) $ \(sU, b1) => pure (emitBuiltin (fcToLoc fc) SymStrBytesLength [sU] b1)
lowerStrNatHook cb fc StrFastConcat (xsTm :: _) lenv _ b0 = lowerListToStr cb fc StringType TStr xsTm lenv b0
lowerStrNatHook cb fc StrFastPack   (xsTm :: _) lenv _ b0 = lowerListToStr cb fc CharType TChar xsTm lenv b0
lowerStrNatHook cb fc StrFastUnpack (sTm :: _) lenv _ b0 =
  bindL (ensureNamedSum fc ["Prelude", "Basics"] "List" [PrimVal fc (PrT CharType)]) $ \lsid =>
  bindL (lowerExprU cb fc lenv sTm TStr b0) $ \(sU, b1) => bindL (ensureStrUnpackFn (fcToLoc fc) lsid) $ \info =>
    pure $ do
      (blen, b2) <- emitBuiltin (fcToLoc fc) SymStrBytesLength [sU] b1
      let (z0, b3) = emitConst (CBits W64 Signed 0) b2
      emitCall (fcToLoc fc) info [sU, z0, blen] b3
lowerStrNatHook cb fc StrIsPrefixOf args lenv _ b0 = bindL (ensureStrIsPrefixFn (fcToLoc fc)) $ \info =>
  lowerTwo cb fc TStr TStr lenv args b0 (\p, s => emitCall (fcToLoc fc) info [p, s])
lowerStrNatHook cb fc StrCharAt args lenv _ b0 = bindL (ensureStrCharAtFn (fcToLoc fc)) $ \info =>
  lowerTwo cb fc TStr ti64 lenv args b0 (\s, i => emitCall (fcToLoc fc) info [s, i])
lowerStrNatHook cb fc NatFromBig (xTm :: _) lenv _ b0 =
  bindL (lowerExprU cb fc lenv xTm TBig b0) $ \(xU, b1) => pure (emitBuiltin (fcToLoc fc) SymNatFromBig [xU] b1)
lowerStrNatHook cb fc NatToBig (xTm :: _) lenv _ b0 = lowerExprU cb fc lenv xTm TBig b0
lowerStrNatHook cb fc NatPlus  args lenv _ b0 = lowerTwo cb fc TBig TBig lenv args b0 (\a, b, s => emitBuiltin (fcToLoc fc) SymBigAdd [a, b] s)
lowerStrNatHook cb fc NatMinus args lenv _ b0 = lowerTwo cb fc TBig TBig lenv args b0 (\a, b => emitHookOp (fcToLoc fc) OpNatMinus [a, b])
lowerStrNatHook cb fc NatMult  args lenv _ b0 = lowerTwo cb fc TBig TBig lenv args b0 (\a, b => emitBuiltin (fcToLoc fc) SymBigMul [a, b])
lowerStrNatHook cb fc NatEq    args lenv _ b0 = lowerTwo cb fc TBig TBig lenv args b0 (\a, b => emitHookOp (fcToLoc fc) (OpNatCmpZero AluEq) [a, b])
lowerStrNatHook cb fc NatLte   args lenv _ b0 = lowerTwo cb fc TBig TBig lenv args b0 (\a, b => emitHookOp (fcToLoc fc) (OpNatCmpZero AluSLe) [a, b])
lowerStrNatHook cb fc NatCmp   args lenv (TSum ordSid) b0 = do
  st <- get LSt; let loc = fcToLoc fc
  case (requireCtorReg loc st.sumReg ordSid 0, requireCtorReg loc st.sumReg ordSid 1, requireCtorReg loc st.sumReg ordSid 2) of
    (Right cLT, Right cEQ, Right cGT) => lowerTwo cb fc TBig TBig lenv args b0 (\a, b => emitHookOp loc (OpNatCmp cLT cEQ cGT) [a, b])
    (Left e, _, _) => failE e; (_, Left e, _) => failE e; (_, _, Left e) => failE e
lowerStrNatHook cb fc (NatDivMod sym) args lenv _ b0 = do
  st <- get LSt
  lowerTwo cb fc TBig TBig lenv args b0 (\a, b => emitHookOp (crashLoc st fc) (OpNatDivMod sym) [a, b])
lowerStrNatHook _ fc _ _ _ _ _ =
  failE (refuse RefPrimitive fc "string/Nat primitive received unexpected arity or type" "check primitive arguments")

bindM : Core (Either FrontErr (Maybe a)) -> (a -> Core (Either FrontErr (Maybe b))) -> Core (Either FrontErr (Maybe b))
bindM m k = bindL m (maybe (ok Nothing) k)

export
traceIndex : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
             FC -> Lazy String -> ClosedTerm -> Core ()
traceIndex fc label closed = when (traceLower !(get LSt)) $ do
  head <- normaliseHead closed
  coreLift (ignore $ fPutStrLn stderr ("[index] " ++ show fc ++ " " ++ force label
    ++ " closed=" ++ show closed ++ " head=" ++ show head))

rank1AxisBound : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core (Maybe (Maybe Integer))
rank1AxisBound rawS = do
  (Ref _ (DataCon _ _) dn, args) <- unwindApp <$> normaliseHead rawS | _ => pure Nothing
  let nTm :: xs :: _ = reverse args | _ => pure Nothing
  Ref _ (DataCon _ _) ln <- pure (fst (unwindApp !(normaliseHead xs))) | _ => pure Nothing
  let True = (classifyDataCon !(toFullNames dn), classifyDataCon !(toFullNames ln)) == (Just DCSnoc, Just DCLin) | False => pure Nothing
  Just <$> closedNatBound nTm

isIndexCon : String -> Name -> Bool
isIndexCon lf n = case splitLeaf n of
  Just ([c, b, a], l) => a.text == "Array" && b.text == "Core" && c.text == "Index" && l.text == lf; _ => False

extractIndex1 : {auto c : Ref Ctxt Defs} -> Term vars -> Core (Maybe (Term vars))
extractIndex1 tm = do
  let (Ref _ (DataCon _ _) dn, args) = unwindApp tm | _ => pure Nothing
      valTm :: qTm :: _ = reverse args | _ => pure Nothing
  pureQ <- case qTm of Local {} => pure True; Ref _ (DataCon _ _) qn => isIndexCon "Lin" <$> toFullNames qn; _ => pure False
  pure (if pureQ && isIndexCon ":<" !(toFullNames dn) then Just valTm else Nothing)

arrayElement : Nat -> LowerM (Maybe Ty)
arrayElement arrSid = bindL (lookupSumInfo arrSid) $ \info =>
  ok $ case map (\si => (si.isUnion, map (.fieldTys) si.ctors)) info of
    Just (False, [[TSum e0], [TSum e1, TIOArray el]]) => if e0 == e1 then Just el else Nothing
    _ => Nothing

ensureIdx1DFn : Loc -> Nat -> Ty -> Ty -> LowerM FnInfo
ensureIdx1DFn loc arrSid jTy elTy =
  let jMode = if jTy == TBig then Borrow else Owned in
  bindL (needCtor loc arrSid 1) $ \cSto =>
    ensureRecipeFn ("__idr_Array_idx1d[" ++ show arrSid ++ "," ++ show jTy ++ "," ++ show elTy ++ "@" ++ show loc ++ "]") "Array_idx1d"
      [(TSum arrSid, Borrow), (jTy, jMode)] elTy (RArrIdx1D loc cSto jTy)

ensureDecEqFn : FC -> Ty -> Nat -> List Ty -> List Ty -> LowerM (Maybe FnInfo)
ensureDecEqFn fc argTy decSid [TSum eqSid] [TClosure noCid] =
  bindL (requireClosHandle fc noCid) $ \noH => case noH.closBinder of
    RuntimeBinder {} =>
      let loc = fcToLoc fc
          key = "__idr_deceq[" ++ show argTy ++ "," ++ show decSid ++ "," ++ show eqSid ++ "," ++ show noCid ++ "]"
          mode = if argTy == TBig then Borrow else Owned
      in bindL (needCtor loc eqSid 0) $ \cEq =>
         bindL (needCtor loc decSid 0) $ \cYes =>
         bindL (needCtor loc decSid 1) $ \cNo =>
           map Just <$> ensureRecipeFn key "deceq" [(argTy, mode), (argTy, mode)] (TSum decSid)
             (RDecEq loc argTy cEq cYes cNo noH)
    ErasedBinder => ok Nothing
ensureDecEqFn _ _ _ _ _ = ok Nothing

emitNatDecEq : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> Ty -> Nat -> Term vars -> Term vars -> LocalEnv vars -> FnBuilder -> LowerM {world} (Maybe (UOpId, FnBuilder))
emitNatDecEq cb fc argTy decSid aTm bTm lenv b0 = bindL (lookupSumInfo decSid) $ \sinfo => case map (.ctors) sinfo of
  Just [cYes, cNo] =>
    bindM (ensureDecEqFn fc argTy decSid cYes.fieldTys cNo.fieldTys) $ \info =>
      map Just <$> lowerTwo cb fc argTy argTy lenv [aTm, bTm] b0 (\a, b => emitCall (fcToLoc fc) info [a, b])
  _ => ok Nothing

public export
tryLowerNatDecEq : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> DecEqKind -> Name -> List (Term vars) -> LocalEnv vars -> Ty ->
                   FnBuilder -> LowerM {world} (Maybe (UOpId, FnBuilder))
tryLowerNatDecEq cb fc FastArrIdx1D _ [aTm, sTm, arrTm, idxTm] lenv expTy b0 = do
  let sCl = substStaticEnv lenv sTm; aCl = substStaticEnv lenv aTm
  traceIndex fc ("axis " ++ show sTm) sCl
  Just jTm <- extractIndex1 idxTm | Nothing => ok Nothing
  Just mAxisBound <- rank1AxisBound sCl | Nothing => ok Nothing
  let jTy = maybe TBig finTyForBound mAxisBound
  bindL (lowerTypeTerm fc aCl) $ \elTy => if elTy /= expTy then ok Nothing
    else bindL (ensureNamedSum fc ["Array", "Core"] "Array" [sCl, aCl]) $ \arrSid =>
         bindM (arrayElement arrSid) $ \elTy' => if elTy' /= elTy then ok Nothing
           else get LSt >>= \st => bindL (ensureIdx1DFn (crashLoc st fc) arrSid jTy elTy) $ \idxFn =>
                bindL (lowerExprU cb fc lenv arrTm (TSum arrSid) b0) $ \(arrU, b1) =>
                bindL (lowerExprU cb fc lenv jTm jTy b1) $ \(jU, b2) =>
                  pure (map Just (emitCall (fcToLoc fc) idxFn [arrU, jU] b2))
tryLowerNatDecEq cb fc dk fullN args lenv (TSum decSid) b0 = case (dk, args) of
  (DecEqFin, [nTm, aTm, bTm]) => do
    mb <- closedNatBound (substStaticEnv lenv nTm)
    emitNatDecEq cb fc (maybe TBig finTyForBound mb) decSid aTm bTm lenv b0
  (DecEqFin, [aTm, bTm])    => emitNatDecEq cb fc TBig decSid aTm bTm lenv b0
  (DecEqStd, [aTm, bTm])    => do
    defs <- get Ctxt
    Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => ok Nothing
    Bind _ _ (Pi _ _ _ dom) _ <- normaliseHead gd.type | _ => ok Nothing
    Ref _ (TyCon _) tn <- pure (fst (unwindApp !(normaliseHead dom))) | _ => ok Nothing
    if classifyTyConName !(toFullNames tn) == Just STNat then emitNatDecEq cb fc TBig decSid aTm bTm lenv b0 else ok Nothing
  (DecEqCore, [tyTm, dictTm, aTm, bTm]) => do
    let tyCl = substStaticEnv lenv tyTm
    Ref _ (TyCon _) tn <- pure (fst (unwindApp !(normaliseHead tyCl))) | _ => ok Nothing
    let known = classifyTyConName !(toFullNames tn)
        True = known == Just STNat || known == Just STFin | False => ok Nothing
    Just method <- storedDecision lenv dictTm | Nothing => ok Nothing
    case (known, method) of
      (Just STNat, DecEqStd) => emitNatDecEq cb fc TBig decSid aTm bTm lenv b0
      (Just STFin, DecEqFin) => do
        argTy <- maybe TBig finTyForBound <$> extractFinBound tyCl
        emitNatDecEq cb fc argTy decSid aTm bTm lenv b0
      _ => ok Nothing
  _ => ok Nothing
tryLowerNatDecEq _ _ _ _ _ _ _ _ = ok Nothing

export
requireLiveFin : {0 world : CheckedWorld} -> FC -> (ty : Ty) -> (n, x : UOpId) -> (b0 : FnBuilder) ->
                 LowerM {world} (res : (UOpId, FnBuilder) ** CoercedVal b0 x TBig ty (Builtin.fst res) (Builtin.snd res))
requireLiveFin fc ty n x b0 =
  let loc = fcToLoc fc in
  case (checkTyEq b0 n TBig, checkTyEq b0 x TBig, checkBoolTrue (finStorage ty)) of
    (Just limOk, Just valOk, Just dstOk) =>
      bindL (ensureFinRecipeFn ("__idr_fin_live[" ++ show ty ++ "@" ++ show loc ++ "]") "fin_live"
               [(TBig, Borrow), (TBig, Owned)] ty (RFinLive loc ty)) $ \(Element fn license) =>
        pure (coerceFinLive loc n x ty fn b0 limOk valOk dstOk (fst license) (fst (snd license)) (snd (snd license)))
    _ => failE (refuseAt RefType loc ("requireLiveFin expects TBig limit/value and Fin storage destination, got " ++ show ty) "use bounded Fin operands")

public export
ensureFinCrashFn : {0 world : CheckedWorld} -> FC -> Ty -> LowerM {world} FnInfo
ensureFinCrashFn fc dstTy =
  let loc = fcToLoc fc in
  map (map (\(Element info _) => info))
    (ensureFinRecipeFn ("__idr_premise_crash[" ++ show dstTy ++ "@" ++ show loc ++ "]") "premise_crash"
       [] dstTy (RFinCrash loc dstTy))

public export
emitFinCoerce : {0 world : CheckedWorld} -> {default CrashPremiseFalse cause : CrashCause} ->
                FC -> (mDstBound : Maybe Integer) -> (uid : UOpId) -> (actTy, expTy : Ty) -> (b0 : FnBuilder) ->
                LowerM {world} (Maybe (res : (UOpId, FnBuilder) ** CoercedVal b0 uid actTy expTy (Builtin.fst res) (Builtin.snd res)))
emitFinCoerce {cause} fc mDstBound uid actTy expTy b0 =
  let loc = fcToLoc fc in
  case checkTyEq b0 uid actTy of
    Nothing => ok Nothing
    Just srcOk => dispatch loc srcOk (planFinCoerce mDstBound actTy expTy) Refl
  where
    runNarrow : (loc : Loc) -> (0 srcOk : tyOfNode b0 uid = Just actTy) ->
                (plan : RecipeFin) -> (0 planned : planFinCoerce mDstBound actTy expTy = Just (InvokeFin plan)) ->
                (bnd : Maybe Integer) -> (dstTy : Ty) ->
                (0 recOk : finCoerceRecipe loc cause mDstBound expTy plan = (RFinNarrowBig loc cause bnd dstTy, [(TBig, Borrow)], dstTy)) ->
                Core (Either FrontErr (Maybe (res : (UOpId, FnBuilder) ** CoercedVal b0 uid actTy expTy (Builtin.fst res) (Builtin.snd res))))
    runNarrow loc srcOk plan planned bnd dstTy recOk =
      let key = "__idr_fin_narrow_big[" ++ show dstTy ++ "," ++ show bnd ++ "," ++ show cause ++ "@" ++ show loc ++ "]"
      in bindL (ensureFinRecipeFn key "fin_narrow_big" [(TBig, Borrow)] dstTy (RFinNarrowBig loc cause bnd dstTy)) $
           \(Element info license) =>
             pure (map Just (coerceFinRecipe loc cause mDstBound uid actTy expTy plan info b0 srcOk planned recOk (fst license) (fst (snd license)) (snd (snd license))))

    dispatch : (loc : Loc) -> (0 srcOk : tyOfNode b0 uid = Just actTy) ->
               (mp : Maybe FinCoercePlan) -> (0 planned : planFinCoerce mDstBound actTy expTy = mp) ->
               Core (Either FrontErr (Maybe (res : (UOpId, FnBuilder) ** CoercedVal b0 uid actTy expTy (Builtin.fst res) (Builtin.snd res))))
    dispatch _ _ Nothing _ = ok Nothing
    dispatch loc srcOk (Just (InlineFin plan)) planned =
      pure (map Just (coerceFinDirect loc mDstBound uid actTy expTy plan b0 srcOk planned))
    dispatch loc srcOk (Just (InvokeFin FCBigGuard)) planned =
      runNarrow loc srcOk FCBigGuard planned mDstBound TUnit Refl
    dispatch loc srcOk (Just (InvokeFin (FCBigToFin bnd))) planned =
      runNarrow loc srcOk (FCBigToFin bnd) planned (Just bnd) expTy Refl
    dispatch loc srcOk (Just (InvokeFin FCImpossibleCrash)) planned =
      bindL (ensureFinRecipeFn ("__idr_premise_crash[" ++ show expTy ++ "@" ++ show loc ++ "]") "premise_crash"
               [] expTy (RFinCrash loc expTy)) $
        \(Element info license) =>
          pure (map Just (coerceFinRecipe loc cause mDstBound uid actTy expTy FCImpossibleCrash info b0 srcOk planned Refl (fst license) (fst (snd license)) (snd (snd license))))

-- Two paths into the same child share its conversion. Project the
-- child only in its own arm and transfer it once to the tail call.
export
ensureUnionFinFn : FC -> SumInfo -> LowerM FnInfo
ensureUnionFinFn fc sinfo = do
  let loc = fcToLoc fc
  st <- get LSt
  bindL (traverseArms loc st.sumReg (numbers sinfo)) $ \armSpecs =>
    ensureRecipeFn ("__idr_union_fin[" ++ show sinfo.sumId ++ "@" ++ show loc ++ "]") "union_fin"
      [(TSum sinfo.sumId, Owned)] TBig (RUnionFin loc armSpecs)
  where
    traverseArms : {0 w : CheckedWorld} -> Loc -> SumRegistry w -> List CtorInfo -> Core (Either FrontErr (List (CtorInfo, UnionArmRecipe)))
    traverseArms _ _ [] = ok []
    traverseArms loc reg (ci :: rest) =
      let withArm : UnionArmRecipe -> Core (Either FrontErr (List (CtorInfo, UnionArmRecipe)))
          withArm arm = bindL (traverseArms loc reg rest) $ \more => ok ((ci, arm) :: more)
      in case ci.fieldTys of
        [] => withArm UArmZero
        [TBig] => withArm UArmBig
        [TSum sid] => case lookupSumInfoReg sid reg of
          Nothing => failE (refuseAt RefType loc ("missing child sum#" ++ show sid ++ " in union_fin") "register child sum")
          Just child => bindL (ensureUnionFinFn fc child) (\childFn => withArm (UArmChild childFn))
        [ty] => withArm (UArmFin ty)
        _ => failE (ErrInternal (show ci.ctorName) Misfit)

public export
ensureFinStrengthenFn : FC -> Nat -> Ty -> Ty -> Maybe Integer -> LowerM FnInfo
ensureFinStrengthenFn fc maySid srcTy dstTy (Just bnd) = let loc = fcToLoc fc in
  let srcMode = if srcTy == TBig then Borrow else Owned in
  bindL (needCtor loc maySid 0) $ \cNothing =>
  bindL (needCtor loc maySid 1) $ \cJust =>
    ensureRecipeFn ("__idr_fin_strengthen[" ++ show maySid ++ "," ++ show srcTy ++ "," ++ show dstTy ++ "," ++ show bnd ++ "]") "fin_strengthen"
      [(srcTy, srcMode)] (TSum maySid) (RFinStrengthenBound loc cNothing cJust srcTy dstTy bnd)
ensureFinStrengthenFn fc maySid _ dstTy Nothing = let loc = fcToLoc fc in
  bindL (needCtor loc maySid 0) $ \cNothing =>
  bindL (needCtor loc maySid 1) $ \cJust =>
    ensureRecipeFn ("__idr_fin_strengthen_dyn[" ++ show maySid ++ "]") "fin_strengthen_dyn"
      [(TBig, Borrow), (TBig, Borrow)] (TSum maySid) (RFinStrengthenDyn loc cNothing cJust dstTy)
