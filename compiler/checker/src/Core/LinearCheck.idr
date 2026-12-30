-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.LinearCheck

import Core.Case.CaseBuilder
import Core.Case.CaseTree
import Core.Context.Log
import Core.Env
import Core.Normalise
import Core.Options
import Core.UnifyState
import Core.Value

import Libraries.Data.IntMap
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Libraries.Data.List.SizeOf
import Libraries.Data.SnocList.SizeOf

import Array
import Data.List
import Data.Nat
import Linear.Notation

%default covering

-- Each use records the binder it consumes; a binder's quantity is the 0/1/ω sum.
Usage : Scoped
Usage vars = List (Var vars)

total
weight : (a -> Nat) -> List a -> Nat
weight w [] = Z
weight w (x :: xs) = w x + weight w xs

total
0 conserved : (w : a -> Nat) -> (xs, ys : List a) ->
              weight w (interleave xs ys) = weight w xs + weight w ys
conserved w [] ys = Refl
conserved w (x :: xs) ys =
  trans (cong (w x +) (trans (conserved w ys xs) (plusCommutative (weight w ys) (weight w xs))))
        (plusAssociative (w x) (weight w xs) (weight w ys))

Uses : Scoped
Uses vars = Array [<length vars] RigCount

closeScope : Usage (n :: vars) -> (RigCount, Usage vars)
closeScope [] = (erased, [])
closeScope (MkVar First :: us) = let (q, outer) = closeScope us in (linear |+| q, outer)
closeScope (MkVar (Later p) :: us) = let (q, outer) = closeScope us in (q, MkVar p :: outer)

binderOf : Var vars -> Index [<length vars]
binderOf (MkVar p) = [<finIdx p]

usesOf : {vars : _} -> Usage vars -> Uses vars
usesOf us = unrestricted $ LArray.withArray [<length vars] erased $ \slots =>
  LArray.freeze (tally us slots)
  where
    tally : Usage vars -> (1 _ : LArray [<length vars] RigCount) -> LArray [<length vars] RigCount
    tally [] slots = slots
    tally (MkVar p :: rest) slots = tally rest (LArray.modify1 slots (finIdx p) (|+| linear))

usesNamed : RigCount -> Var vars -> Usage vars -> Nat
usesNamed Rig0 _ _ = 0
usesNamed Rig1 _ _ = 1
usesNamed RigW v us = weight (\u => if u == v then 1 else 0) us

evaluatedOnce : RigCount -> RigCount
evaluatedOnce rigc = if isErased rigc then erased else linear

letQuantity : Env Term vars -> RigCount -> Usage vars -> RigCount
letQuantity envΓ rigc vs = if not (isErased rigc) && any consumed vs then linear else rigc
  where
    consumed : Var vars -> Bool
    consumed (MkVar p) = isLinear (multiplicityAt p envΓ)

data HoleUse = TakesUse | TakesNone

holeUseOf : RigCount -> HoleUse
holeUseOf used = if isErased used then TakesUse else TakesNone

remainingUse : HoleUse -> Bool -> HoleUse
remainingUse _ True = TakesNone
remainingUse u False = u

-- `RewriteHoles` mutates open hole Pi quantities during elaboration;
-- `ProbeHoles` is read-only for final admission and ignores Rig0 formals.
data HoleOp : Scope -> Type where
  RewriteHoles : HoleUse -> List (Var vars) -> HoleOp vars
  ProbeHoles   : HoleOp vars

weakenOp : HoleOp vars -> HoleOp (n :: vars)
weakenOp (RewriteHoles u zs) = RewriteHoles u (map weaken zs)
weakenOp ProbeHoles = ProbeHoles

setOpUse : HoleUse -> HoleOp vars -> HoleOp vars
setOpUse u (RewriteHoles _ zs) = RewriteHoles u zs
setOpUse _ ProbeHoles = ProbeHoles

stepOp : HoleOp vars -> Bool -> HoleOp vars
stepOp (RewriteHoles u zs) h = RewriteHoles (remainingUse u h) zs
stepOp ProbeHoles _ = ProbeHoles

undotQTT : NF vars -> NF vars
undotQTT (NErased _ (Dotted tm)) = undotQTT tm
undotQTT tm = tm

mutual
  scanErased : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
               HoleOp vars -> Env Term vars -> Var vars -> Term vars -> Core Bool
  scanErased ProbeHoles _ _ _ = pure False
  scanErased (RewriteHoles _ zs) envΓ var t = scanHoles (RewriteHoles TakesNone zs) envΓ var t

  scanArgs : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
             HoleOp vars -> Env Term vars -> Var vars -> List (Term vars) -> Core Bool
  scanArgs _ _ _ [] = pure False
  scanArgs op envΓ var (a :: as) = do
    h <- scanHoles op envΓ var a
    case op of
         ProbeHoles => if h then pure True else scanArgs ProbeHoles envΓ var as
         RewriteHoles _ _ => (h ||) <$> scanArgs (stepOp op h) envΓ var as

  -- Walk application arguments against Pi quantities. `isHoleArgs` also
  -- matches bare `Local` arguments when probing a non-syntactic-Pi Hole type.
  scanPiArgs : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
               (isHoleArgs : Bool) -> HoleOp vars -> Env Term vars -> Var vars ->
               NF vars -> List (Term vars) -> Core Bool
  scanPiArgs _ _ _ _ _ [] = pure False
  scanPiArgs isHoleArgs op envΓ var fty args@(a :: as) = case undotQTT fty of
    NBind _ _ (Pi _ q _ _) sc => do
      h <- if isErased q
              then scanErased op envΓ var a *> pure False
              else if isHoleArgs
                      then case a of
                                Local _ _ v _ => pure (varIdx var == v)
                                _ => scanHoles op envΓ var a
                      else scanHoles op envΓ var a
      let stop = case op of { ProbeHoles => h; RewriteHoles _ _ => False }
      if stop then pure True
         else case as of
                   [] => pure h
                   _ => do cod <- applyScope !(get Ctxt) sc (toClosure defaultOpts envΓ a)
                           let op' = if isErased q then op else stepOp op h
                           (h ||) <$> scanPiArgs isHoleArgs op' envΓ var cod as
    _ => case op of
              ProbeHoles => pure False
              RewriteHoles _ zs => scanArgs (RewriteHoles TakesNone zs) envΓ var args

  scanHoleType : {vars : Scope} -> {0 vs : Scope} ->
                 {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                 HoleOp vars -> Env Term vars -> Var vars ->
                 Term vs -> List (Term vars) -> Core (Bool, Term vs)
  scanHoleType op envΓ var (Bind fc n b@(Let {}) sc) args = do
    (found, rest) <- scanHoleType op envΓ var sc args
    pure (found, Bind fc n b rest)
  scanHoleType op envΓ var (Bind bfc nm (Pi fc' c e ty) sc) (Local _ _ v _ :: as) =
    if varIdx var == v
       then case op of
                 ProbeHoles =>
                   if not (isErased c) then pure (True, Bind bfc nm (Pi fc' c e ty) sc)
                      else do (m, _) <- scanHoleType ProbeHoles envΓ var sc as
                              pure (m, Bind bfc nm (Pi fc' c e ty) sc)
                 RewriteHoles useInHole zs => do
                   (_, scty) <- scanHoleType (RewriteHoles TakesNone zs) envΓ var sc as
                   let c' = case useInHole of { TakesUse => if isErased c then erased else linear; TakesNone => erased }
                   let taken = case useInHole of { TakesUse => not (isErased c); TakesNone => True }
                   pure (taken, Bind bfc nm (Pi fc' c' e ty) scty)
       else do (matched, scty) <- scanHoleType op envΓ var sc as
               let c' = case op of
                             RewriteHoles _ zs => if elem v (map varIdx zs) then erased else c
                             ProbeHoles => c
               pure (matched, Bind bfc nm (Pi fc' c' e ty) scty)
  scanHoleType op envΓ var (Bind bfc nm (Pi fc' c e ty) sc) (a :: as) =
    if isErased c
       then do ignore $ scanErased op envΓ var a
               (matched, scty) <- scanHoleType op envΓ var sc as
               pure (matched, Bind bfc nm (Pi fc' c e ty) scty)
       else case op of
                 ProbeHoles => do
                   h <- scanHoles ProbeHoles envΓ var a
                   if h then pure (True, Bind bfc nm (Pi fc' c e ty) sc)
                      else do (m, _) <- scanHoleType ProbeHoles envΓ var sc as
                              pure (m, Bind bfc nm (Pi fc' c e ty) sc)
                 RewriteHoles useInHole zs => do
                   h <- scanHoles (RewriteHoles TakesNone zs) envΓ var a
                   (matched, scty) <- scanHoleType (RewriteHoles (remainingUse useInHole h) zs) envΓ var sc as
                   pure (h || matched, Bind bfc nm (Pi fc' c e ty) scty)
  scanHoleType ProbeHoles _ _ ty _ = pure (False, ty)
  scanHoleType (RewriteHoles _ zs) envΓ var ty as = (, ty) <$> scanArgs (RewriteHoles TakesNone zs) envΓ var as

  scanLetHole : {vars : Scope} -> {x : Name} ->
                {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                HoleOp vars -> Env Term vars -> Var vars -> RigCount ->
                Binder (Term vars) -> Term vars -> Term (x :: vars) -> Core Bool
  scanLetHole op envΓ (MkVar p) q b val sc =
    if isErased q
       then scanErased op envΓ (MkVar p) val *> scanHoles (weakenOp op) (b :: envΓ) (MkVar (Later p)) sc
       else do h <- scanHoles op envΓ (MkVar p) val
               case op of
                    ProbeHoles => if h then pure True else scanHoles ProbeHoles (b :: envΓ) (MkVar (Later p)) sc
                    RewriteHoles _ _ => (h ||) <$> scanHoles (weakenOp (stepOp op h)) (b :: envΓ) (MkVar (Later p)) sc

  scanHoles : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              HoleOp vars -> Env Term vars -> Var vars -> Term vars -> Core Bool
  scanHoles op envΓ var (Bind _ _ b@(Let _ q val _) sc) = scanLetHole op envΓ var q b val sc
  scanHoles op envΓ var (Bind _ _ b@(PLet _ q val _) sc) = scanLetHole op envΓ var q b val sc
  scanHoles op envΓ (MkVar p) (Bind _ _ b@(Pi {}) sc) =
    case op of { ProbeHoles => pure False; RewriteHoles _ zs => scanHoles (weakenOp (RewriteHoles TakesNone zs)) (b :: envΓ) (MkVar (Later p)) sc }
  scanHoles op envΓ (MkVar p) (Bind _ _ b@(PVTy {}) sc) =
    case op of { ProbeHoles => pure False; RewriteHoles _ zs => scanHoles (weakenOp (RewriteHoles TakesNone zs)) (b :: envΓ) (MkVar (Later p)) sc }
  scanHoles op envΓ (MkVar p) (Bind _ _ b sc) = scanHoles (weakenOp op) (b :: envΓ) (MkVar (Later p)) sc
  scanHoles op envΓ var (Meta _ _ i args) = do
    defs <- get Ctxt
    Just gdef <- lookupCtxtExact (Resolved i) (gamma defs)
      | Nothing => scanArgs (setOpUse TakesNone op) envΓ var args
    case definition gdef of
         Hole {} => case op of
           ProbeHoles => case gdef.type of
             Bind _ _ (Pi {}) _ => fst <$> scanHoleType ProbeHoles envΓ var gdef.type args
             _ => if null args then pure False else scanPiArgs True ProbeHoles envΓ var !(nfClosed defs envΓ gdef.type) args
           RewriteHoles _ _ => do
             (matched, ty') <- scanHoleType op envΓ var gdef.type args
             when (matched && ty' /= gdef.type) $ do
               updateTy i ty'
               logTerm "quantity.hole.update" 5 ("New type of " ++ show (fullname gdef)) ty'
               logTerm "quantity.hole.update" 5 ("Updated from " ++ show (fullname gdef)) gdef.type
             pure matched
         _ => scanPiArgs False op envΓ var !(nfClosed defs envΓ gdef.type) args
  scanHoles op envΓ var (As _ _ a p) = do
    h <- scanHoles op envΓ var a
    (h ||) <$> scanHoles (stepOp op h) envΓ var p
  scanHoles op envΓ var (TDelayed _ _ t) = scanErased op envΓ var t
  scanHoles op envΓ var (Erased _ (Dotted t)) = scanErased op envΓ var t
  scanHoles op envΓ var (TDelay _ _ _ t) = scanHoles op envΓ var t
  scanHoles op envΓ var (TForce _ _ t) = scanHoles op envΓ var t
  scanHoles op envΓ var tm@(App {}) = case getFnArgs tm of
    (Ref _ _ fn, args) => do
      defs <- get Ctxt
      maybe (pure False) (\g => scanPiArgs False op envΓ var !(nfClosed defs envΓ g.type) args)
            !(lookupCtxtExact fn (gamma defs))
    (Local _ _ _ prf, args) => do
      let MkBinderTail same shift b _ = getBinderTail prf envΓ
      scanPiArgs False op envΓ var !(getNF (GlueTail same shift envΓ (binderType b))) args
    (f, args) => scanArgs op envΓ var (f :: args)
  scanHoles _ _ _ _ = pure False

heldIn : Term vars -> Maybe (Var vars)
heldIn (Local _ _ _ p) = Just (MkVar p)
heldIn (As _ UseLeft _ pat) = heldIn pat
heldIn (As _ UseRight as pat) = let under = heldIn pat in under *> (heldIn as <|> under)
heldIn _ = Nothing

localUses : {vars : Scope} -> {idx : Nat} -> (0 p : IsVar x idx vars) ->
            FC -> (available, rig : RigCount) -> Core (Usage vars)
localUses p fc available rig = do
  when (available < rig) (throw (LinearMisuse fc (nameAt p) available rig))
  pure (if isLinear rig then [MkVar p] else [])

data CaseUse : {0 ns : Scope} -> (0 ty : Term ns) -> Type where
  KeepRest : CaseUse ty
  KeepPi : CaseUse sc -> CaseUse (Bind bfc n (Pi pfc q argForm dom) sc)
  ErasePi : CaseUse sc -> CaseUse (Bind bfc n (Pi pfc Rig1 argForm dom) sc)

keepArg : CaseUse sc -> CaseUse (Bind bfc n (Pi pfc q argForm dom) sc)
keepArg KeepRest = KeepRest
keepArg use = KeepPi use

caseUses : (ty : Term ns) -> List (Maybe (Var vs)) -> Uses vs -> Usage vs -> CaseUse ty
caseUses (Bind _ _ (Pi _ Rig1 _ _) sc) (Just v :: args) uses taken =
  let rest = caseUses sc args uses taken in
  if isErased (uses !! binderOf v) && not (elem v taken) then ErasePi rest else keepArg rest
caseUses (Bind _ _ (Pi {}) sc) (_ :: args) uses taken = keepArg (caseUses sc args uses taken)
caseUses _ _ _ _ = KeepRest

applyUses : Nat -> NatSet -> (ty : Term ns) -> CaseUse ty -> (Term ns, NatSet)
applyUses _ es ty KeepRest = (ty, es)
applyUses i es (Bind fc n b@(Pi {}) sc) (KeepPi rest) =
  let (sc', out) = applyUses (S i) es sc rest in (Bind fc n b sc', out)
applyUses i es (Bind fc n (Pi loc Rig1 info dom) sc) (ErasePi rest) =
  let (sc', out) = applyUses (S i) (NatSet.insert i es) sc rest in
  (Bind fc n (Pi loc Rig0 info dom) sc', out)

------------------------------------------------------------------------------
-- One indexed bidirectional QTT kernel (`OpenElab` and read-only `FinalAdmit`)
------------------------------------------------------------------------------

||| Pending definitional equality obligation deferred only when an open
||| metavariable blocks pure conversion during solution checking.
public export
data TypeObligation : Type where
  MkTypeObligation : {vars : Scope} -> FC -> Env Term vars ->
                     (got : NF vars) -> (expected : NF vars) -> TypeObligation

hasOpenMeta : Defs -> NF vars -> Core Bool
hasOpenMeta defs nf = anyM isOpen (IntMap.keys (nfMetas (Just defs.gamma) IntMap.empty nf))
  where
    isOpen : Int -> Core Bool
    isOpen i = do
      Just gdef <- lookupCtxtExact (Resolved i) (gamma defs) | Nothing => pure False
      pure $ case definition gdef of
                  Hole {} => True; Guess {} => True; BySearch {} => True; Delayed => True; _ => False

unwindApp : List (FC, Term vars) -> Term vars -> (Term vars, List (FC, Term vars))
unwindApp acc (App afc g a) = unwindApp ((afc, a) :: acc) g
unwindApp acc hd = (hd, acc)

expectConv : {vars : Scope} -> {auto c : Ref Ctxt Defs} ->
             FC -> (envΓ : Env Term vars) -> (x₁, x₂ : NF vars) -> Core (List TypeObligation)
expectConv fc envΓ x₁ x₂ = do
  defs <- get Ctxt
  if !(convert defs envΓ x₁ x₂) then pure []
     else if !(hasOpenMeta defs x₁) || !(hasOpenMeta defs x₂)
             then pure [MkTypeObligation fc envΓ x₁ x₂]
             else throw (CantConvert fc (gamma defs) envΓ
                                     !(quoteCleared defs envΓ x₁)
                                     !(quoteCleared defs envΓ x₂))

weakenGlued : {vars : Scope} -> {auto c : Ref Ctxt Defs} ->
              Env Term (x :: vars) -> Glued vars -> Core (Glued (x :: vars))
weakenGlued env' (GlueTerm _ tm) = pure (GlueTerm env' (weaken tm))
weakenGlued env' (GlueClosed _ args ty) = pure (GlueClosed env' (map weaken args) ty)
weakenGlued env' (GlueType fc u) = pure (GlueType fc u)
weakenGlued env' (GlueErased fc) = pure (GlueErased fc)
weakenGlued env' g = GlueTerm env' . weaken <$> getTerm g

data CheckMode : (0 out : Scoped) -> (0 obs : Type) -> Type where
  OpenElab   : CheckMode Term ()
  FinalAdmit : (visiting : IntMap ()) -> CheckMode (\_ => ()) (List TypeObligation)

noObs : (m : CheckMode out obs) -> obs
noObs OpenElab = ()
noObs (FinalAdmit _) = []

joinObs : (m : CheckMode out obs) -> obs -> obs -> obs
joinObs OpenElab _ _ = ()
joinObs (FinalAdmit _) a b = a ++ b

outTerm : (m : CheckMode out obs) -> Term vars -> out vars
outTerm OpenElab tm = tm
outTerm (FinalAdmit _) _ = ()

fromOut : (m : CheckMode out obs) -> out vars -> Term vars -> Term vars
fromOut OpenElab t _ = t
fromOut (FinalAdmit _) _ orig = orig

rebuildApp : {0 out : Scoped} -> (m : CheckMode out obs) -> out vars -> List (FC, out vars) -> out vars
rebuildApp OpenElab hd [] = hd
rebuildApp OpenElab hd ((afc, a) :: rest) = rebuildApp OpenElab (App afc hd a) rest
rebuildApp (FinalAdmit _) _ _ = ()

outBind : (m : CheckMode out obs) -> FC -> (x : Name) -> Binder (Term vars) -> out (x :: vars) -> out vars
outBind OpenElab fc x b sc = Bind fc x b sc
outBind (FinalAdmit _) _ _ _ _ = ()

outAs : (m : CheckMode out obs) -> FC -> UseSide -> out vars -> out vars -> out vars
outAs OpenElab fc s a p = As fc s a p
outAs (FinalAdmit _) _ _ _ _ = ()

outDelayed : (m : CheckMode out obs) -> FC -> LazyReason -> out vars -> out vars
outDelayed OpenElab fc r ty = TDelayed fc r ty
outDelayed (FinalAdmit _) _ _ _ = ()

outForce : (m : CheckMode out obs) -> FC -> LazyReason -> out vars -> out vars
outForce OpenElab fc r v = TForce fc r v
outForce (FinalAdmit _) _ _ _ = ()

bindUses : (m : CheckMode out obs) -> Maybe (Binder (Term vars)) -> Usage vars -> Usage vars -> Usage vars
bindUses OpenElab _ usedb usedOut = interleave usedb usedOut
bindUses (FinalAdmit _) Nothing _ _ = []
bindUses (FinalAdmit _) (Just _) usedb usedOut = interleave usedb usedOut

checkUseMode : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
               CheckMode out obs -> FC -> Name ->
               (binderRig, rig, used : RigCount) -> Var vars ->
               Env Term vars -> Usage vars -> Lazy (Usage vars) ->
               Term vars -> Lazy Bool -> Core Bool
checkUseMode OpenElab fc nm binderRig rig used pos envΓ usage zs tm affine = do
  let True = isLinear binderRig | False => pure False
  found <- if IntMap.isEmpty (holes !(get UST)) then pure False
              else scanHoles (RewriteHoles (holeUseOf used) (force zs)) envΓ pos tm
  when (isLinear rig && not (isLinear used) && not (isErased used && (found || force affine))) $
    throw (LinearUsed fc (usesNamed used pos usage) nm)
  pure (found && isErased used)
checkUseMode (FinalAdmit _) fc nm binderRig rig used pos envΓ usage _ tm affine = do
  let True = not (isErased rig) && isLinear binderRig && not (isLinear used) | False => pure False
  let okAff = isErased used && force affine
  found <- if isErased used && not (IntMap.isEmpty (holes !(get UST)))
              then scanHoles ProbeHoles envΓ pos tm
              else pure False
  unless (okAff || (isErased used && found)) $
    throw (LinearUsed fc (usesNamed used pos usage) nm)
  pure (found && isErased used)

checkEnvUsage : {done : SnocList Name} -> {vars : Scope} ->
                {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                CheckMode out obs -> FC -> Env Term (done <>> vars) ->
                (held : List (Maybe (Var (done <>> vars)))) -> SizeOf done -> RigCount ->
                Env Term vars -> Usage (done <>> vars) -> Uses (done <>> vars) ->
                Term (done <>> vars) -> Core (Usage (done <>> vars))
checkEnvUsage m fc _ held s rig [] _ _ _ = pure []
checkEnvUsage m fc fullEnv held s rig {vars = nm :: xs} (b :: envΓ) usage uses tm = do
  let pos = mkVarChiply s
  taken <- checkUseMode m fc nm (multiplicity b) rig (uses !! binderOf pos)
                        pos fullEnv usage [] tm (elem (Just pos) held)
  rest <- checkEnvUsage m fc fullEnv held (s :< nm) rig envΓ usage uses tm
  pure (if taken then pos :: rest else rest)

-- The outermost application of a spine instantiates its codomain only for a further elimination.
data Reading : (0 result : Scoped) -> Type where
  CountUses : Reading (\_ => ())
  InferType : Reading Glued

observed : Reading result -> Glued vs -> result vs
observed CountUses _ = ()
observed InferType ty = ty

codomain : {auto c : Ref Ctxt Defs} -> Reading result -> Defs ->
           Env Term vs -> ScopeClosure vs -> Term vs -> Core (result vs)
codomain CountUses _ _ _ _ = pure ()
codomain InferType defs envΓ sc arg = glueBack envΓ <$> applyScope defs sc (toClosure defaultOpts envΓ arg)

bindResult : {vars : Scope} -> {auto c : Ref Ctxt Defs} ->
             (need : Reading result) -> FC -> Env Term vars -> (x : Name) ->
             Maybe (Binder (Term vars)) -> result (x :: vars) -> Core (result vars)
bindResult CountUses _ _ _ _ _ = pure ()
bindResult InferType fc _ _ Nothing _ = pure (gType fc (MN (known Ktop) 0))
bindResult InferType fc envΓ x (Just tb) sct = gnf envΓ . Bind fc x tb <$> getTerm sct

delayResult : {vars : Scope} -> {auto c : Ref Ctxt Defs} ->
              (need : Reading result) -> FC -> LazyReason -> Env Term vars ->
              result vars -> Core (result vars)
delayResult CountUses _ _ _ _ = pure ()
delayResult InferType fc r envΓ gty = gnf envΓ . TDelayed fc r <$> getTerm gty

forceMetaResult : {vars : Scope} ->
                  (m : CheckMode out obs) -> (need : Reading result) ->
                  FC -> LazyReason -> RigCount -> out vars -> Usage vars ->
                  Core (out vars, result vars, Usage vars, obs)
forceMetaResult OpenElab need fc r rig valOut u =
  if isErased rig
     then pure (TForce fc r valOut, observed need (gErased fc), u, ())
     else throw (GenericMsg fc "Not a delayed type")
forceMetaResult (FinalAdmit _) _ fc _ _ _ _ = throw (GenericMsg fc "Not a delayed type")

mutual
  checkSpineArg : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                  (m : CheckMode out obs) -> RigCount -> RigCount -> Env Term vars ->
                  Closure vars -> Term vars -> Core (out vars, Term vars, Usage vars, obs)
  checkSpineArg OpenElab rig q envΓ _ arg =
    if isErased rig
       then do a' <- erasedArg envΓ arg; pure (a', a', [], ())
       else do (a', au) <- usedArg (q |*| rig) envΓ arg; pure (a', a', au, ())
  checkSpineArg m@(FinalAdmit _) rig q envΓ dom arg = do
    (au, ao) <- checkCore m Z (rig |*| q) envΓ arg (GlueClosure envΓ dom)
    pure ((), arg, au, ao)

  elimSpine : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              (m : CheckMode out obs) -> (need : Reading result) ->
              RigCount -> Env Term vars -> FC -> Glued vars -> List (FC, Term vars) ->
              Core (List (FC, out vars), result vars, Usage vars, obs)
  elimSpine m CountUses _ _ _ _ [] = pure ([], (), [], noObs m)
  elimSpine m InferType _ _ _ gty [] = pure ([], gty, [], noObs m)
  elimSpine m need rig envΓ _ gty ((afc, arg) :: rest) = do
    defs <- get Ctxt
    chargeWork defs.gamma.sessionTrace { spineTraversals $= S }
    case undotQTT !(getNF gty) of
      NBind _ _ (Pi _ q _ dom) sc => do
        (aOut, aOrig, aUses, aObs) <- checkSpineArg m rig q envΓ dom arg
        defs' <- get Ctxt
        case rest of
          [] => do res <- codomain need defs' envΓ sc aOrig
                   pure ([(afc, aOut)], res, aUses, aObs)
          _ => do cod <- codomain InferType defs' envΓ sc aOrig
                  (outs, res, restUses, restObs) <- elimSpine m need rig envΓ afc cod rest
                  pure ((afc, aOut) :: outs, res, interleave aUses restUses, joinObs m aObs restObs)
      NApp _ (NRef _ n) _ => do
        Just _ <- lookupCtxtExact n (gamma defs) | _ => throw (UndefinedName afc n)
        throw (NotFunctionType afc envΓ !(getTerm gty))
      other => throw (NotFunctionType afc envΓ !(quoteCleared defs envΓ other))

  erasedArg : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              Env Term vars -> Term vars -> Core (Term vars)
  erasedArg _ t@(Local {}) = pure t
  erasedArg envΓ t = (\(t', _, _, _) => t') <$> synthCore OpenElab CountUses erased envΓ t

  usedArg : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
            RigCount -> Env Term vars -> Term vars -> Core (Term vars, Usage vars)
  usedArg Rig0 envΓ t = (, []) <$> erasedArg envΓ t
  usedArg rig envΓ t@(Local fc _ _ p) = (t,) <$> localUses p fc (multiplicityAt p envΓ) rig
  usedArg rig envΓ t = (\(t', _, u, _) => (t', u)) <$> synthCore OpenElab CountUses rig envΓ t

  checkSub : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
             (m : CheckMode out obs) -> RigCount -> Env Term vars ->
             Term vars -> Lazy (Glued vars) -> Core (out vars, Usage vars, obs)
  checkSub OpenElab rig envΓ tm _ = do (t', u) <- usedArg rig envΓ tm; pure (t', u, ())
  checkSub m@(FinalAdmit _) rig envΓ tm exp = do (u, o) <- checkCore m Z rig envΓ tm (force exp); pure ((), u, o)

  checkBinder : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                (m : CheckMode out obs) -> RigCount -> Env Term vars -> Binder (Term vars) ->
                Core (Binder (Term vars), RigCount, Env Term vars, Maybe (Binder (Term vars)), Usage vars, obs)
  checkBinder m rig envΓ b = case b of
    Pi pfc q p ty => do
      (d', _, o) <- checkSub m (rig |*| q) envΓ ty (gType pfc (MN (known Ktop) 0))
      pure (Pi pfc q p (fromOut m d' ty), if isErased rig then erased else top, envΓ, Nothing, [], o)
    PVTy pfc q ty => do
      (d', _, o) <- checkSub m erased envΓ ty (gType pfc (MN (known Ktop) 0))
      let scRig = case m of { OpenElab => if isErased rig then erased else linear; FinalAdmit _ => erased }
      pure (PVTy pfc q (fromOut m d' ty), scRig, envΓ, Nothing, [], o)
    Lam lfc q p ty => do
      let env0 = if rig == top then eraseLinear envΓ else envΓ
      (d', _, o) <- checkSub m erased envΓ ty (gType lfc (MN (known Ktop) 0))
      let dTm = fromOut m d' ty
      pure (Lam lfc q p dTm, if isErased rig then erased else linear, env0, Just (Pi lfc q p dTm), [], o)
    PVar pfc q p ty => do
      (d', _, o) <- checkSub m erased envΓ ty (gType pfc (MN (known Ktop) 0))
      let dTm = fromOut m d' ty
      let scRig = case m of { OpenElab => if isErased rig then erased else linear; FinalAdmit _ => rig }
      pure (PVar pfc q p dTm, scRig, envΓ, Just (PVTy pfc q dTm), [], o)
    Let lfc q val ty => bound Let lfc q val ty rig
    PLet lfc q val ty => bound PLet lfc q val ty
      (case m of { OpenElab => if isErased rig then erased else linear; FinalAdmit _ => rig })
    where
      bound : (FC -> RigCount -> Term vars -> Term vars -> Binder (Term vars)) ->
              FC -> RigCount -> Term vars -> Term vars -> RigCount ->
              Core (Binder (Term vars), RigCount, Env Term vars, Maybe (Binder (Term vars)), Usage vars, obs)
      bound mk lfc q val ty scRig = do
        (t', _, oT) <- checkSub m erased envΓ ty (gType lfc (MN (known Ktop) 0))
        let tTm = fromOut m t' ty
        (v', valUses, oV) <- checkSub m (rig |*| evaluatedOnce q) envΓ val (gnf envΓ tTm)
        let b' = mk lfc (letQuantity envΓ q valUses) (fromOut m v' val) tTm
        pure (b', scRig, envΓ, Just b', valUses, joinObs m oT oV)

  checkBindScope : {vars : Scope} -> {x : Name} ->
                   {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                   (m : CheckMode out obs) -> (need : Reading result) ->
                   FC -> RigCount -> Env Term (x :: vars) ->
                   Maybe (Binder (Term vars)) -> Term (x :: vars) ->
                   Core (out (x :: vars), result (x :: vars), Usage (x :: vars), obs)
  checkBindScope OpenElab need fc scRig bodyEnv Nothing sc = do
    (sc', _, u, ()) <- synthCore OpenElab CountUses scRig bodyEnv sc
    pure (sc', observed need (gType fc (MN (known Ktop) 0)), u, ())
  checkBindScope OpenElab need _ scRig bodyEnv (Just _) sc =
    synthCore OpenElab need scRig bodyEnv sc
  checkBindScope m@(FinalAdmit _) need fc scRig bodyEnv Nothing sc = do
    (u, o) <- checkCore m Z scRig bodyEnv sc (gType fc (MN (known Ktop) 0))
    pure ((), observed need (gType fc (MN (known Ktop) 0)), u, o)
  checkBindScope m@(FinalAdmit _) need _ scRig bodyEnv (Just _) sc =
    synthCore m need scRig bodyEnv sc

  checkAsSide : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                (m : CheckMode out obs) -> RigCount -> Env Term vars -> Term vars ->
                Core (out vars, obs)
  checkAsSide OpenElab rig envΓ as = do (a', _) <- usedArg rig envΓ as; pure (a', ())
  checkAsSide m@(FinalAdmit _) _ envΓ as = do
    ((), _, _, o) <- synthCore m CountUses erased envΓ as
    pure ((), o)

  synthCore : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              (m : CheckMode out obs) -> (need : Reading result) ->
              RigCount -> Env Term vars -> Term vars ->
              Core (out vars, result vars, Usage vars, obs)
  synthCore m need rig envΓ tm@(Local fc _ _ prf) = do
    let MkBinderTail same shift b _ = getBinderTail prf envΓ
    uses <- localUses prf fc (multiplicity b) rig
    pure (outTerm m tm, observed need (GlueTail same shift envΓ (binderType b)), uses, noObs m)
  synthCore OpenElab need rig envΓ tm@(Ref fc nt fn) = do
    Nothing <- unlisted nt fn | Just sol => synthCore OpenElab need rig envΓ (embed sol)
    logC "quantity" 15 $ pure "synth Ref \{show nt} \{show !(toFullNames fn)}"
    ty <- lcheckDef fc rig fn
    pure (tm, observed need (GlueClosed envΓ [] ty), [], ())
  synthCore m@(FinalAdmit visiting) need rig envΓ (Ref fc nt fn) = do
    Nothing <- unlisted nt fn | Just sol => synthCore m need rig envΓ (embed sol)
    Just gdef <- lookupCtxtExact fn (gamma !(get Ctxt)) | Nothing => throw (UndefinedName fc fn)
    when (gdef.multiplicity < rig) $ throw (LinearMisuse fc !(getFullName fn) gdef.multiplicity rig)
    -- The case telescope still includes captures its clauses can discharge.
    -- Project their usage here without rewriting the pending definition.
    let done : ClosedTerm -> List TypeObligation -> Core ((), result vars, Usage vars, List TypeObligation)
        done = \ty, obs => pure ((), observed need (GlueClosed envΓ [] ty), [], obs)
    let PMDef _ _ (PendingCase _ cs) = gdef.definition | _ => done gdef.type []
    let False = isErased rig | True => done gdef.type []
    let Just idx = getNameID fn (gamma !(get Ctxt)) | Nothing => throw (UndefinedName fc fn)
    when (isJust (IntMap.lookup idx visiting)) $
      throw (GenericMsg fc "Cyclic pending case")
    (use, _, _, obs) <- getArgUsage (FinalAdmit (IntMap.insert idx () visiting)) linear gdef.type cs
    done (fst (applyUses 0 gdef.eraseArgs gdef.type use)) obs
  synthCore OpenElab need rig envΓ (Meta fc n idx args) = do
    defs <- get Ctxt
    Just gdef <- lookupCtxtExact (Resolved idx) (gamma defs) | _ => throw (UndefinedName fc n)
    solution <- metaSolution (definition gdef)
    let elsewhere = case gdef.type of { Erased {} => solution; _ => Nothing }
    logC "quantity" 10 $ do
      def <- case definition gdef of
        PMDef _ _ body => walkTree body (\leaf, tree => case tree of
          STerm _ x => show <$> (toFullNames =<< leafTerm leaf x)
          _ => pure "")
        _ => pure ""
      pure (show rig ++ ": " ++ show n ++ " " ++ show fc ++ "\n" ++ show def)
    case branchZero elsewhere solution rig of
      Just fn => synthCore OpenElab need rig envΓ (expandMeta fc fn args)
      Nothing =>
        if (case definition gdef of { Hole {} => True; _ => isErased rig })
           then do args' <- traverse (erasedArg envΓ) args
                   case gdef.type of
                        Erased {} => pure ()
                        mty => ignore $ applyPiArgs fc defs envΓ !(nfClosed defs envΓ mty) args'
                   pure (Meta fc n idx args', observed need (GlueClosed envΓ args' gdef.type), [], ())
           else do (outs, res, uses, ()) <- elimSpine OpenElab need rig envΓ fc (GlueClosed envΓ [] gdef.type) (map (fc,) args)
                   pure (Meta fc n idx (map snd outs), res, uses, ())
  synthCore (FinalAdmit visiting) need rig envΓ (Meta fc n idx args) = do
    when (isJust (IntMap.lookup idx visiting)) $
      throw (GenericMsg fc ("Cyclic metavariable reference: " ++ show n))
    Just gdef <- lookupCtxtExact (Resolved idx) (gamma !(get Ctxt)) | Nothing => throw (UndefinedName fc n)
    let m = FinalAdmit (IntMap.insert idx () visiting)
    -- Check every supplied argument, even an unused one. Only the body
    -- determines which captures the instantiated solution actually spends.
    sol <- if isErased rig then pure Nothing else metaSolution gdef.definition
    case sol of
      Just fn => do
        (_, res, _, obs) <- elimSpine m InferType erased envΓ fc (GlueClosed envΓ [] gdef.type) (map (fc,) args)
        (uses, extra) <- checkCore m Z rig envΓ (expandMeta fc fn args) res
        pure ((), observed need res, uses, obs ++ extra)
      Nothing => do
        let argRig = case definition gdef of { Hole {} => erased; _ => rig }
        (_, res, uses, obs) <- elimSpine m need argRig envΓ fc (GlueClosed envΓ [] gdef.type) (map (fc,) args)
        pure ((), res, uses, obs)
  synthCore m need rig envΓ (Bind fc x b sc) = do
    (b', scRig, env0, wrapTy, usedb, obsB) <- checkBinder m rig envΓ b
    let bodyEnv = extend x b' env0
    (scOut, sct, usedsc, obsSc) <- checkBindScope m need fc scRig bodyEnv wrapTy sc
    let (usedIn, usedOut) = closeScope usedsc
    let doCheck = case (m, b') of
                       (FinalAdmit _, PVar {}) => False
                       (FinalAdmit _, Pi {}) => False
                       (FinalAdmit _, PVTy {}) => False
                       _ => True
    when doCheck $
      ignore $ checkUseMode m fc x (multiplicity b') scRig usedIn first bodyEnv usedsc
                            (map weaken (getErased env0)) (fromOut m scOut sc) False
    res <- bindResult need fc envΓ x wrapTy sct
    let uses = bindUses m wrapTy usedb usedOut
    pure (outBind m fc x b' scOut, res, uses, joinObs m obsB obsSc)
  synthCore m need rig envΓ tm@(App fc _ _) = do
    let (hd, args) = unwindApp [] tm
    case hd of
      Ref rc nt n => do
        Nothing <- unlisted nt n | Just fn => synthCore m need rig envΓ (expandMeta rc fn (map snd args))
        stepApp hd args
      _ => stepApp hd args
    where
      stepApp : Term vars -> List (FC, Term vars) -> Core (out vars, result vars, Usage vars, obs)
      stepApp hd args = do
        (hdOut, ghd, hdUses, hdObs) <- synthCore m InferType rig envΓ hd
        (outs, res, spUses, spObs) <- elimSpine m need rig envΓ fc ghd args
        pure (rebuildApp m hdOut outs, res, interleave hdUses spUses, joinObs m hdObs spObs)
  synthCore m need rig envΓ (As fc s as pat) = do
    (asOut, asObs) <- checkAsSide m rig envΓ as
    (patOut, pty, u, pObs) <- synthCore m need rig envΓ pat
    pure (outAs m fc s asOut patOut, pty, u, joinObs m asObs pObs)
  synthCore m need rig envΓ (TDelayed fc r ty) = do
    (tyOut, u, obs) <- checkSub m rig envΓ ty (gType fc (MN (known Ktop) 0))
    pure (outDelayed m fc r tyOut,
          observed need (gType fc (MN (known Ktop) 0)), u, obs)
  synthCore OpenElab need rig envΓ (TDelay fc d ty val) = do
    ty' <- erasedArg envΓ ty
    (val', gty, u, ()) <- synthCore OpenElab need rig envΓ val
    res <- delayResult need fc d.reason envΓ gty
    pure (TDelay fc d ty' val', res, u, ())
  synthCore m@(FinalAdmit _) need rig envΓ (TDelay fc d ty val) = do
    (_, tyObs) <- checkCore m Z erased envΓ ty (gType fc (MN (known Ktop) 0))
    (u, valObs) <- checkCore m Z rig envΓ val (gnf envΓ ty)
    pure ((), observed need (gnf envΓ (TDelayed fc d.reason ty)), u, tyObs ++ valObs)
  synthCore m need rig envΓ (TForce fc r val) = do
    (valOut, gty, u, obs) <- synthCore m InferType rig envΓ val
    case undotQTT !(getNF gty) of
      NDelayed _ r' narg =>
        if compatible r r'
           then pure (outForce m fc r valOut,
                      observed need (glueBack envΓ narg), u, obs)
           else throw (GenericMsg fc "Incompatible lazy reason in force")
      NApp _ (NMeta {}) _ => forceMetaResult m need fc r rig valOut u
      _ => throw (GenericMsg fc "Not a delayed type")
  synthCore m need _ envΓ tm@(PrimVal fc c) = pure (outTerm m tm, observed need (gnf envΓ (primValType fc c)), [], noObs m)
  synthCore m need _ _ tm@(TType fc _) = pure (outTerm m tm, observed need (gType fc (MN (known Ktop) 0)), [], noObs m)
  synthCore OpenElab need _ _ tm@(Erased fc _) = pure (tm, observed need (gErased fc), [], ())
  synthCore m@(FinalAdmit _) need _ envΓ (Erased _ (Dotted t)) = synthCore m need erased envΓ t
  synthCore (FinalAdmit _) _ _ _ (Erased fc _) = throw (GenericMsg fc "Cannot synthesize type of erased placeholder")

  checkLet : {vars : Scope} -> {x : Name} ->
             {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
             CheckMode (\_ => ()) (List TypeObligation) -> Nat -> RigCount -> Env Term vars -> FC ->
             (FC -> RigCount -> Term vars -> Term vars -> Binder (Term vars)) ->
             FC -> RigCount -> Term vars -> Term vars -> Term (x :: vars) -> Glued vars ->
             Core (Usage vars, List TypeObligation)
  checkLet m (S innerAmb) rig envΓ fc mk lfc q val ty sc exp = do
    let bEnv0 = extend x (mk lfc q val ty) envΓ
    bodyExp <- weakenGlued bEnv0 exp
    (scUses0, scObs0) <- checkCore m innerAmb rig bEnv0 sc bodyExp
    let (usedIn0, usedOut0) = closeScope scUses0
    if isErased usedIn0
       then pure (usedOut0, scObs0)
       else do
         (_, tyObs) <- checkCore m Z erased envΓ ty (gType lfc (MN (known Ktop) 0))
         (valUses, valObs) <- checkCore m Z (rig |*| evaluatedOnce q) envΓ val (gnf envΓ ty)
         let letQ = letQuantity envΓ q valUses
         let bEnv = extend x (mk lfc letQ val ty) envΓ
         (scUses, scObs) <- if not (isLinear q) && isLinear letQ
                               then do bodyExp' <- weakenGlued bEnv exp
                                       checkCore m innerAmb rig bEnv sc bodyExp'
                               else pure (scUses0, scObs0)
         let (usedIn, usedOut) = closeScope scUses
         unless (isErased usedIn) $
           ignore $ checkUseMode m fc x letQ rig usedIn first bEnv scUses [] sc True
         pure (interleave valUses usedOut, tyObs ++ valObs ++ scObs)
  checkLet m Z rig envΓ fc mk lfc q val ty sc exp = do
    (_, tyObs) <- checkCore m Z erased envΓ ty (gType lfc (MN (known Ktop) 0))
    (valUses, valObs) <- checkCore m Z (rig |*| evaluatedOnce q) envΓ val (gnf envΓ ty)
    let letQ = letQuantity envΓ q valUses
    let bEnv = extend x (mk lfc letQ val ty) envΓ
    bodyExp <- weakenGlued bEnv exp
    (scUses, scObs) <- checkCore m Z rig bEnv sc bodyExp
    let (usedIn, usedOut) = closeScope scUses
    ignore $ checkUseMode m fc x letQ rig usedIn first bEnv scUses [] sc False
    pure (interleave valUses usedOut, tyObs ++ valObs ++ scObs)

  checkCore : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              CheckMode (\_ => ()) (List TypeObligation) -> Nat -> RigCount ->
              Env Term vars -> Term vars -> Glued vars -> Core (Usage vars, List TypeObligation)
  checkCore m ambient _ envΓ (Erased _ (Dotted t)) exp = checkCore m ambient erased envΓ t exp
  checkCore _ _ rig _ (Erased fc _) exp =
    if isErased rig then pure ([], [])
       else case !(getNF exp) of
                 NErased _ Placeholder => pure ([], [])
                 NErased _ Impossible => pure ([], [])
                 _ => throw (GenericMsg fc "Erased placeholder at non-erased type")
  checkCore m ambient rig envΓ (Bind fc x (Lam lfc q info dom) sc) exp = do
    defs <- get Ctxt
    let bodyRig = if isErased rig then erased else linear
    let env0 = if rig == top then eraseLinear envΓ else envΓ
    let (affine, innerAmb) = case ambient of { S k => (True, k); Z => (False, Z) }
    (pq, domObs, bodyEnv, bodyExp) <- case exp of
      GlueTerm _ (Bind _ _ (Pi _ pq _ pdom) psc) => do
        when (q /= pq) $ throw (LinearMisuse lfc x pq q)
        dObs <- checkDom defs dom (gnf envΓ pdom)
        let bEnv = extend x (Lam lfc q info (case dom of { Erased _ Placeholder => pdom; _ => dom })) env0
        pure (pq, dObs, bEnv, GlueTerm bEnv (compatTerm (Ext Pre) psc))
      _ => case undotQTT !(getNF exp) of
        NBind _ _ (Pi _ pq _ pdom) psc => do
          when (q /= pq) $ throw (LinearMisuse lfc x pq q)
          dObs <- checkDom defs dom (GlueClosure envΓ pdom)
          pdomTm <- quoteType defs envΓ pdom
          let bEnv = extend x (Lam lfc q info (case dom of { Erased _ Placeholder => pdomTm; _ => dom })) env0
          xn <- genVarName (known Kx)
          scTm <- quoteType defs envΓ !(applyScope defs psc (toClosure defaultOpts envΓ (Ref lfc Bound xn)))
          pure (pq, dObs, bEnv, GlueTerm bEnv (refsToLocals (Add x xn None) scTm))
        other => throw (CantConvert lfc (gamma defs) envΓ (Bind fc x (Lam lfc q info dom) sc) !(quoteCleared defs envΓ other))
    (scUses, scObs) <- checkCore m innerAmb bodyRig bodyEnv sc bodyExp
    let (usedIn, usedOut) = closeScope scUses
    unless (affine && isErased usedIn) $ ignore $ checkUseMode m fc x pq bodyRig usedIn first bodyEnv scUses [] sc affine
    pure (usedOut, domObs ++ scObs)
    where
      checkDom : Defs -> Term vars -> Glued vars -> Core (List TypeObligation)
      checkDom _ (Erased _ Placeholder) _ = pure []
      checkDom defs d pdom = do
        ((), _, _, dObs1) <- synthCore m InferType erased envΓ d
        (dObs1 ++) <$> expectConv lfc envΓ !(nf defs envΓ d) !(getNF pdom)
  checkCore m ambient rig envΓ (Bind fc x (Let lfc q val ty) sc) exp = checkLet m ambient rig envΓ fc Let lfc q val ty sc exp
  checkCore m ambient rig envΓ (Bind fc x (PLet lfc q val ty) sc) exp = checkLet m ambient rig envΓ fc PLet lfc q val ty sc exp
  checkCore m _ rig envΓ tm@(TDelay fc d ty val) exp = do
    expNF <- getNF exp
    case undotQTT expNF of
      NDelayed _ r inner =>
        if compatible d.reason r
           then do (_, tyObs1) <- checkCore m Z erased envΓ ty (gType fc (MN (known Ktop) 0))
                   tyObs2 <- expectConv fc envΓ !(nf !(get Ctxt) envΓ ty) inner
                   (valUses, valObs) <- checkCore m Z rig envΓ val (glueBack envΓ inner)
                   pure (valUses, tyObs1 ++ tyObs2 ++ valObs)
           else do defs <- get Ctxt; throw (CantConvert fc (gamma defs) envΓ tm !(quoteCleared defs envΓ expNF))
      _ => do ((), got, uses, obs1) <- synthCore m InferType rig envΓ tm
              (uses,) . (obs1 ++) <$> expectConv fc envΓ !(getNF got) expNF
  checkCore m _ rig envΓ tm exp = do
    ((), got, uses, obs1) <- synthCore m InferType rig envΓ tm
    (uses,) . (obs1 ++) <$> expectConv (getLoc tm) envΓ !(getNF got) !(getNF exp)

  getArgUsage : {auto c : Ref Ctxt Defs} -> {auto e : Ref UST UState} ->
                (m : CheckMode out obs) -> RigCount -> (ty : ClosedTerm) -> List Clause -> Core (CaseUse ty, List Clause, Bool, obs)
  getArgUsage m rig ty pats = do
    (use, cl, changed, firstObs) :: rest <- traverse getPUsage pats | [] => pure (KeepRest, [], False, noObs m)
    traverse_ (\(other, _, _, _) => agree ty use other) rest
    let extra = foldr (\(_, _, _, o), acc => joinObs m o acc) (noObs m) rest
    pure (use, cl :: map (\(_, c, _, _) => c) rest, changed || any (\(_, _, ch, _) => ch) rest, joinObs m firstObs extra)
    where
      getPUsage : Clause -> Core (CaseUse ty, Clause, Bool, obs)
      getPUsage (MkClause penv lhs rhs un) = do
        logEnv "quantity" 10 "Env" penv
        logTerm "quantity" 10 "LHS" lhs
        logTerm "quantity" 5 "Linear check in case RHS" rhs
        (out, _, used, extra) <- synthCore m CountUses rig penv rhs
        let rhs' = fromOut m out rhs
        log "quantity" 10 $ "Used: " ++ show used
        let held = map heldIn (getArgs lhs)
        let uses = usesOf used
        taken <- checkEnvUsage m (getLoc rhs) penv held [<] rig penv used uses rhs'
        pure (caseUses ty held uses taken, MkClause penv lhs rhs' un, rhs /= rhs', extra)

      agree : (t : Term ns) -> CaseUse t -> CaseUse t -> Core ()
      agree _ KeepRest KeepRest = pure ()
      agree (Bind _ _ _ sc) (KeepPi xs) (KeepPi ys) = agree sc xs ys
      agree (Bind _ _ _ sc) (KeepPi xs) KeepRest = agree sc xs KeepRest
      agree (Bind _ _ _ sc) KeepRest (KeepPi ys) = agree sc KeepRest ys
      agree (Bind _ _ _ sc) (ErasePi xs) (ErasePi ys) = agree sc xs ys
      agree (Bind _ n _ _) _ _ =
        throw (GenericMsg (getLoc ty) ("Inconsistent usage of " ++ show n ++ " in case branches"))

  lcheckDef : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              FC -> RigCount -> Name -> Core ClosedTerm
  lcheckDef fc rig n = do
    defs <- get Ctxt
    Just def <- lookupCtxtExact n (gamma defs) | Nothing => throw (UndefinedName fc n)
    when (def.multiplicity < rig) $ throw (LinearMisuse fc !(getFullName n) def.multiplicity rig)
    let PMDef info args (PendingCase tree cs) = def.definition | _ => pure def.type
    let False = isErased rig | True => pure def.type
    let Just idx = getNameID n (gamma defs) | Nothing => throw (UndefinedName fc n)
    Right (use, checked, changed, ()) <- attempt [] (getArgUsage OpenElab linear def.type cs)
      | Left err => throw err
    let (ty, es) = applyUses 0 def.eraseArgs def.type use
    let revised = { type := ty, eraseArgs := es } def
    body <- case use of
      KeepRest => if changed then rebuilt revised info checked else pure (PMDef info args (LiveBody tree cs))
      _ => rebuilt revised info checked
    atotal <- toResolvedNames (NS builtinNS (knownUN Kassert_total))
    freshRefs <- case body of
      PMDef _ _ b => NameMap.toList . CaseTree.addRefs atotal NameMap.empty <$> treeOf b
      _ => pure (NameMap.toList (CaseTree.addRefs atotal NameMap.empty tree))
    ignore $ addDef (Resolved idx) ({ definition := body, refersToM := Just freshRefs } revised)
    logTerm "quantity" 5 ("New type of " ++ show def.fullname) ty
    logTerm "quantity" 5 ("Updated from " ++ show def.fullname) def.type
    pure ty
    where
      rebuilt : GlobalDef -> PMDefInfo -> List Clause -> Core Def
      rebuilt def info cs = do
        countWork { allocations $= S }
        (args ** (tree, _)) <- definitionTree def.location (multiplicity def) def.fullname def.type cs
        pure (PMDef info args (LiveBody tree cs))

-- Linearity check an elaborated term.
export
linearCheck : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              FC -> RigCount -> Env Term vars -> Term vars -> Core (Term vars)
linearCheck fc rig envΓ tm = do
  logTerm "quantity" 5 "Linearity check on " tm
  logEnv "quantity" 5 "In env" envΓ
  (tm', used) <- usedArg rig envΓ tm
  log "quantity" 5 $ "Used: " ++ show used
  ignore $ checkEnvUsage OpenElab fc envΓ [] [<] rig envΓ used (usesOf used) tm'
  pure tm'

||| Bidirectional QTT acceptance check of a closed candidate solution against
||| its declared type and multiplicity. Read-only: mutates neither Ctxt nor UST.
export
checkSolutionQTT : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                   FC -> RigCount -> (ambient : Nat) ->
                   (rhs : ClosedTerm) -> (expectedTy : ClosedTerm) ->
                   Core (List TypeObligation)
checkSolutionQTT fc rig ambient rhs expectedTy
    = snd <$> checkCore (FinalAdmit IntMap.empty) ambient rig Env.empty rhs (gnf Env.empty expectedTy)
