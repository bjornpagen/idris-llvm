-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Erased standalone laws verifying `UOp.Props` agrees identically with
||| `UOp.Arena` across all 38 instructions.
module UOp.Proofs.Props

import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Props
import UOp.Types

%default total

public export
record PropsLaws (ins : Instruction) where
  constructor CheckedProps
  0 invEq       : instrInvalidatesHeapReads ins = instInvalidatesHeapReads ins
  0 retEq       : instrRetainsInSlot ins = retainsInSlot ins
  0 nonPureKept : canEliminate (localEffects ins) = False -> instrMustKeep ins = True
  0 invKept     : instrInvalidatesHeapReads ins = True -> instrMustKeep ins = True
  0 retKept     : instrRetainsInSlot ins = True -> instrMustKeep ins = True

0 okProps : {0 ins : Instruction} ->
            {auto 0 inv : instrInvalidatesHeapReads ins = instInvalidatesHeapReads ins} ->
            {auto 0 ret : instrRetainsInSlot ins = retainsInSlot ins} ->
            (0 f : canEliminate (localEffects ins) = False -> instrMustKeep ins = True) ->
            (0 fi : instrInvalidatesHeapReads ins = True -> instrMustKeep ins = True) ->
            (0 fr : instrRetainsInSlot ins = True -> instrMustKeep ins = True) ->
            PropsLaws ins
okProps f fi fr = CheckedProps inv ret f fi fr

0 okKeep : {0 ins : Instruction} ->
           {auto 0 inv : instrInvalidatesHeapReads ins = instInvalidatesHeapReads ins} ->
           {auto 0 ret : instrRetainsInSlot ins = retainsInSlot ins} ->
           {auto 0 np : instrMustKeep ins = True} ->
           PropsLaws ins
okKeep = okProps (\_ => np) (\_ => np) (\_ => np)

0 okPure : {0 ins : Instruction} ->
           {auto 0 inv : instrInvalidatesHeapReads ins = instInvalidatesHeapReads ins} ->
           {auto 0 ret : instrRetainsInSlot ins = retainsInSlot ins} ->
           {auto 0 pu : canEliminate (localEffects ins) = True} ->
           {auto 0 ninv : instrInvalidatesHeapReads ins = False} ->
           {auto 0 nret : instrRetainsInSlot ins = False} ->
           PropsLaws ins
okPure = okProps
  (\h => absurd (trans (sym pu) h))
  (\h => absurd (trans (sym ninv) h))
  (\h => absurd (trans (sym nret) h))

0 allocPropsLaws : (k : AllocKind) -> PropsLaws (InstAlloc k)
allocPropsLaws AllocHeapUncounted = okKeep
allocPropsLaws AllocHeapObject    = okKeep
allocPropsLaws AllocBuffer        = okKeep
allocPropsLaws AllocIORef         = okKeep
allocPropsLaws AllocArena         = okKeep
allocPropsLaws AllocLocal         = okKeep
allocPropsLaws AllocShared        = okKeep
allocPropsLaws AllocPeer          = okKeep
allocPropsLaws AllocBuilder       = okKeep
allocPropsLaws AllocCaf           = okKeep

0 holePropsLaws : (hk : HoleKind) -> PropsLaws (InstHole hk)
holePropsLaws HoleRoot      = okKeep
holePropsLaws (HoleField _) = okKeep
holePropsLaws HoleFill      = okKeep
holePropsLaws HoleTake      = okKeep

0 orTrueR : (a : Bool) -> (a || True) = True
orTrueR True  = Refl
orTrueR False = Refl

0 extPropsLaws : (bs : BuiltinSym) -> PropsLaws (InstExtCall (BuiltinCall bs))
extPropsLaws bs = CheckedProps Refl Refl (keepExt (builtinExtSym bs)) (invExt (builtinExtSym bs)) absurd
  where
    0 keepExt : (s : ExtSym) -> canEliminate s.effects = False ->
                (not (canEliminate s.effects) || extSymInvalidatesHeapReads s) = True
    keepExt s h = rewrite h in Refl

    0 invExt : (s : ExtSym) -> extSymInvalidatesHeapReads s = True ->
               (not (canEliminate s.effects) || extSymInvalidatesHeapReads s) = True
    invExt s h = rewrite h in orTrueR (not (canEliminate s.effects))

0 isRetainSlot : InstrProps -> Bool
isRetainSlot p = case p.ownership of
  IOwnRetainSlot => True
  _              => False

0 aluRowProps : {0 ins : Instruction} -> (b : Bool) ->
                (0 eq : instrProps ins = aluProps b) ->
                (0 inv : instInvalidatesHeapReads ins = False) ->
                (0 ret : retainsInSlot ins = False) ->
                PropsLaws ins
aluRowProps True  eq inv ret = CheckedProps
  (trans (cong (.invalidatesHeapReads) eq) (sym inv))
  (trans (cong isRetainSlot eq) (sym ret))
  (\_ => cong (.mustKeep) eq)
  (\_ => cong (.mustKeep) eq)
  (\_ => cong (.mustKeep) eq)
aluRowProps False eq inv ret = CheckedProps
  (trans (cong (.invalidatesHeapReads) eq) (sym inv))
  (trans (cong isRetainSlot eq) (sym ret))
  (\h => absurd (trans (sym (cong (canEliminate . (.effects)) eq)) h))
  (\h => absurd (trans (sym (cong (.invalidatesHeapReads) eq)) h))
  (\h => absurd (trans (sym (cong isRetainSlot eq)) h))

public export
0 instrPropsLaws : (ins : Instruction) -> PropsLaws ins
instrPropsLaws (InstConst _)                  = okPure
instrPropsLaws (InstAlu op)                   = aluRowProps (aluRequiresNonZero op) Refl Refl Refl
instrPropsLaws (InstCast op)                  = aluRowProps (castNeedsFinite op) Refl Refl Refl
instrPropsLaws InstWhere                      = okPure
instrPropsLaws (InstJump _)                   = okPure
instrPropsLaws (InstSwitch _ _)               = okPure
instrPropsLaws InstReturn                     = okPure
instrPropsLaws (InstCall _)                   = okKeep
instrPropsLaws (InstTailCall _)               = okKeep
instrPropsLaws (InstGuard _ _ _)              = okKeep
instrPropsLaws (InstCrash _ _)                = okKeep
instrPropsLaws (InstCon _ _ _)                = okPure
instrPropsLaws (InstField _ _ _)              = okPure
instrPropsLaws InstTag                        = okPure
instrPropsLaws (InstLambda _ _)               = okPure
instrPropsLaws InstApply                      = okKeep
instrPropsLaws (InstMemoDelay _ _)            = okPure
instrPropsLaws (InstMemoForce _)              = okKeep
instrPropsLaws (InstArrayBuild _ _)           = okKeep
instrPropsLaws InstArrayIndex                 = okKeep
instrPropsLaws (InstArrayView _)              = okPure
instrPropsLaws (InstRange _ _)                = okKeep
instrPropsLaws (InstReduce _ _ _)             = okKeep
instrPropsLaws (InstSync _)                   = okKeep
instrPropsLaws (InstAlloc k)                  = allocPropsLaws k
instrPropsLaws InstLoad                       = okKeep
instrPropsLaws InstStore                      = okKeep
instrPropsLaws (InstExchange _ _)             = okKeep
instrPropsLaws (InstArrayUpdate _)            = okKeep
instrPropsLaws (InstShuffle _)                = okKeep
instrPropsLaws InstDup                        = okKeep
instrPropsLaws (InstDrop _)                   = okKeep
instrPropsLaws InstIsUnique                   = okPure
instrPropsLaws (InstReset _)                  = okKeep
instrPropsLaws (InstReuse _ _ _)              = okKeep
instrPropsLaws (InstHole hk)                  = holePropsLaws hk
instrPropsLaws (InstFrameOp _ _)              = okKeep
instrPropsLaws (InstExtCall (BuiltinCall bs)) = extPropsLaws bs
instrPropsLaws (InstExtCall (RustCall _))     = okKeep

public export
0 propsInvalidatesAgrees : (ins : Instruction) -> instrInvalidatesHeapReads ins = instInvalidatesHeapReads ins
propsInvalidatesAgrees ins = (instrPropsLaws ins).invEq

public export
0 propsRetainsAgrees : (ins : Instruction) -> instrRetainsInSlot ins = retainsInSlot ins
propsRetainsAgrees ins = (instrPropsLaws ins).retEq

public export
0 droppableIsNotMustKeep : (ins : Instruction) -> instrDroppable ins = not (instrMustKeep ins)
droppableIsNotMustKeep _ = Refl

public export
0 mustKeepCoversNonPure : (ins : Instruction) -> canEliminate (localEffects ins) = False -> instrMustKeep ins = True
mustKeepCoversNonPure ins = (instrPropsLaws ins).nonPureKept

public export
0 invalidatesImpliesMustKeep : (ins : Instruction) -> instrInvalidatesHeapReads ins = True -> instrMustKeep ins = True
invalidatesImpliesMustKeep ins = (instrPropsLaws ins).invKept

public export
0 retainsImpliesMustKeep : (ins : Instruction) -> instrRetainsInSlot ins = True -> instrMustKeep ins = True
retainsImpliesMustKeep ins = (instrPropsLaws ins).retKept

public export
0 pureEffDoesNotImplyDroppable :
  (localEffects InstLoad = UOp.Effects.pureEff, instrMustKeep InstLoad = True,
   localEffects (InstSync FenceDevice) = UOp.Effects.pureEff, instrMustKeep (InstSync FenceDevice) = True)
pureEffDoesNotImplyDroppable = (Refl, Refl, Refl, Refl)

public export
0 nodeFinNarrowMustKeep :
  (nd : UOpNode) -> (b : Bits64) ->
  (0 iEq : nd.instr = InstCast CastBitcast) ->
  (0 tEq : nd.ty = TFin b) ->
  (nodeMustKeep nd = True, nodeDroppable nd = False, (nodeProps nd).effects = UOp.Effects.effCrash)
nodeFinNarrowMustKeep _ _ iEq tEq = rewrite iEq in rewrite tEq in (Refl, Refl, Refl)

public export
0 nodeDroppableIsNotMustKeep : (nd : UOpNode) -> nodeDroppable nd = not (nodeMustKeep nd)
nodeDroppableIsNotMustKeep _ = Refl

public export
0 nodeCastAgreesWithGuard :
  (nd : UOpNode) -> (op : CastOp) -> (0 iEq : nd.instr = InstCast op) ->
  nodeProps nd = aluProps (castNeedsGuard op nd.ty)
nodeCastAgreesWithGuard nd op iEq = case op of
  CastZExt      => rewrite iEq in Refl
  CastSExt      => rewrite iEq in Refl
  CastTrunc     => rewrite iEq in Refl
  CastSIToFP    => rewrite iEq in Refl
  CastUIToFP    => rewrite iEq in Refl
  CastFPToSI    => rewrite iEq in Refl
  CastFPToUI    => rewrite iEq in Refl
  CastNumWiden  => rewrite iEq in Refl
  CastNumNarrow => rewrite iEq in Refl
  CastBitcast   => case nd.ty of
    TFin _ => rewrite iEq in Refl
    TUnit => rewrite iEq in Refl
    TBool => rewrite iEq in Refl
    TInt _ _ => rewrite iEq in Refl
    TF64 => rewrite iEq in Refl
    TChar => rewrite iEq in Refl
    TBig => rewrite iEq in Refl
    TStr => rewrite iEq in Refl
    TBuilder => rewrite iEq in Refl
    TSum _ => rewrite iEq in Refl
    TProd _ => rewrite iEq in Refl
    TArray _ _ => rewrite iEq in Refl
    TLArray _ _ => rewrite iEq in Refl
    TBuffer => rewrite iEq in Refl
    TIORef _ => rewrite iEq in Refl
    TIOArray _ => rewrite iEq in Refl
    TClosure _ => rewrite iEq in Refl
    TMemo _ => rewrite iEq in Refl
    THolePtr _ => rewrite iEq in Refl
    TReuseTok => rewrite iEq in Refl
    TF32 => rewrite iEq in Refl
    TF16 => rewrite iEq in Refl
    TBF16 => rewrite iEq in Refl
    TF8E4M3 => rewrite iEq in Refl
    TF8E5M2 => rewrite iEq in Refl
    TPacked4 _ => rewrite iEq in Refl
    TVec _ _ => rewrite iEq in Refl

public export
0 nodeMustKeepCoversInstr : (nd : UOpNode) -> instrMustKeep nd.instr = True -> nodeMustKeep nd = True
nodeMustKeepCoversInstr nd h with (nodeIsFinNarrow nd)
  _ | True  = Refl
  _ | False = h

public export
0 nodeDroppableImpliesInstrDroppable : (nd : UOpNode) -> nodeDroppable nd = True -> instrDroppable nd.instr = True
nodeDroppableImpliesInstrDroppable nd h with (nodeIsFinNarrow nd)
  _ | True  = absurd h
  _ | False = h

public export
0 nodePropsNonPureKept : (nd : UOpNode) -> canEliminate (nodeProps nd).effects = False -> nodeMustKeep nd = True
nodePropsNonPureKept nd h with (nodeIsFinNarrow nd)
  _ | True  = Refl
  _ | False = mustKeepCoversNonPure nd.instr h

public export
0 nodeInvalidatesAgrees : (nd : UOpNode) -> (nodeProps nd).invalidatesHeapReads = instInvalidatesHeapReads nd.instr
nodeInvalidatesAgrees nd with (nodeIsFinNarrow nd) proof eq
  _ | False = propsInvalidatesAgrees nd.instr
  _ | True  = case nd.instr of
    InstCast CastBitcast => Refl
    InstCast CastZExt => absurd eq
    InstCast CastSExt => absurd eq
    InstCast CastTrunc => absurd eq
    InstCast CastSIToFP => absurd eq
    InstCast CastUIToFP => absurd eq
    InstCast CastFPToSI => absurd eq
    InstCast CastFPToUI => absurd eq
    InstCast CastNumWiden => absurd eq
    InstCast CastNumNarrow => absurd eq
    InstConst _ => absurd eq
    InstAlu _ => absurd eq
    InstWhere => absurd eq
    InstJump _ => absurd eq
    InstSwitch _ _ => absurd eq
    InstReturn => absurd eq
    InstCall _ => absurd eq
    InstTailCall _ => absurd eq
    InstGuard _ _ _ => absurd eq
    InstCrash _ _ => absurd eq
    InstCon _ _ _ => absurd eq
    InstField _ _ _ => absurd eq
    InstTag => absurd eq
    InstLambda _ _ => absurd eq
    InstApply => absurd eq
    InstMemoDelay _ _ => absurd eq
    InstMemoForce _ => absurd eq
    InstArrayBuild _ _ => absurd eq
    InstArrayIndex => absurd eq
    InstArrayView _ => absurd eq
    InstRange _ _ => absurd eq
    InstReduce _ _ _ => absurd eq
    InstSync _ => absurd eq
    InstAlloc _ => absurd eq
    InstLoad => absurd eq
    InstStore => absurd eq
    InstExchange _ _ => absurd eq
    InstArrayUpdate _ => absurd eq
    InstShuffle _ => absurd eq
    InstDup => absurd eq
    InstDrop _ => absurd eq
    InstIsUnique => absurd eq
    InstReset _ => absurd eq
    InstReuse _ _ _ => absurd eq
    InstHole _ => absurd eq
    InstFrameOp _ _ => absurd eq
    InstExtCall _ => absurd eq
