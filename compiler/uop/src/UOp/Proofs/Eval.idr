-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Erased soundness, observational-equivalence, and linked-module simulation
||| proofs over `UOp.Eval`.
|||
||| Contains zero computational/executable code and zero `UOp.Pass.*` imports.
module UOp.Proofs.Eval

import Control.WellFounded
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Data.Vect
import Decidable.Equality
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.Eval
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Value

%default total

-- Shared erased boolean / equality helpers

0 splitAnd : {0 a, b : Bool} -> (a && b) = True -> (a = True, b = True)
splitAnd {a = True} {b = True} Refl = (Refl, Refl)
splitAnd {a = False} Refl impossible
splitAnd {a = True} {b = False} Refl impossible

0 mkAnd : {0 a, b : Bool} -> a = True -> b = True -> (a && b) = True
mkAnd Refl Refl = Refl

0 rightEq : {0 a, b : Type} -> {0 x, y : b} -> the (Either a b) (Right x) = Right y -> x = y
rightEq Refl = Refl

0 headRowEq : {0 k, kind : Kind} -> {0 a : Addr k} -> {0 st : State kind} -> {0 s : State k} ->
              (0 sk : Maybe (kind = k)) -> headRowTy sk a st = Right s ->
              (eq : kind = k ** replace {p = State} eq st = s)
headRowEq (Just Refl) eq = (Refl ** rightEq eq)
headRowEq Nothing eq = absurd eq

0 eqNatTrue : (a, b : Nat) -> (a == b) = True -> a = b
eqNatTrue Z Z _ = Refl
eqNatTrue (S a) (S b) eq = cong S (eqNatTrue a b eq)
eqNatTrue Z (S _) eq = absurd eq
eqNatTrue (S _) Z eq = absurd eq

0 ltNotEq : (a, b : Nat) -> (a < b) = True -> (a == b) = False
ltNotEq Z Z lt = absurd lt
ltNotEq Z (S _) _ = Refl
ltNotEq (S _) Z lt = absurd lt
ltNotEq (S a) (S b) lt = ltNotEq a b lt

0 aliveImpliesPresent : {0 k : Kind} -> {0 a : Addr k} -> {0 h : Heap} ->
                        addrAlive a h = True -> addrPresent a h = True
aliveImpliesPresent {a} {h} ok with (stateAt a h)
  _ | Right (Live _ _)  = Refl
  _ | Right (Static _)  = Refl
  _ | Right (Token _ _) = Refl
  _ | Right Dead        = absurd ok
  _ | Left _            = absurd ok

0 addrOkPresent : (ad : Bool) -> {0 k : Kind} -> {0 a : Addr k} -> {0 h : Heap} ->
                  addrOk ad a h = True -> addrPresent a h = True
addrOkPresent False ok = aliveImpliesPresent ok
addrOkPresent True  ok = ok

0 lookupElemNat : (x : Nat) -> (y : val) -> (rows : List (Nat, val)) ->
                  lookup x rows = Just y -> Elem (x, y) rows
lookupElemNat _ _ [] eq = absurd eq
lookupElemNat x y ((k, v) :: rest) eq with (x == k) proof p
  _ | True = rewrite eqNatTrue x k p in rewrite justInj eq in Here
  _ | False = There (lookupElemNat x y rest eq)

0 elemKeyLt : {0 bound, n : Nat} -> {0 x : val} -> {0 rows : List (Nat, val)} ->
              allKeysBelow bound rows = True -> Elem (n, x) rows -> (n < bound) = True
elemKeyLt {rows = ((_, _) :: _)} ok Here = fst (splitAnd ok)
elemKeyLt {rows = ((_, _) :: _)} ok (There p) = elemKeyLt (snd (splitAnd ok)) p

0 rowAtToElem : {0 k : Kind} -> {0 a : Addr k} -> {0 s : State k} ->
                (rows : List (Nat, (j : Kind ** State j))) ->
                rowAt a rows = Right s ->
                Elem (a.number, (k ** s)) rows
rowAtToElem rows eq with (lookup a.number rows) proof lk
  _ | Nothing = absurd eq
  _ | Just (kind ** st) =
        let (Refl ** sEq) = headRowEq (sameKind kind k) eq
        in rewrite sym sEq in lookupElemNat a.number (kind ** st) rows lk

export
0 findElem : (p : a -> Bool) -> (xs : List a) -> find p xs = Just x -> Elem x xs
findElem _ [] eq = absurd eq
findElem p (y :: ys) eq with (p y)
  _ | True  = rewrite justInj eq in Here
  _ | False = There (findElem p ys eq)

public export
0 rejectedExtNotChecked : {0 imports : RustRegistry} -> {0 ext : External} ->
                          {0 argTys : List Ty} -> {0 retTy : Ty} -> {0 err : ExtSymError} ->
                          parseExternalCall imports ext argTys retTy = Left err ->
                          CheckedOpaque imports (OpqExt ext) argTys retTy -> Void
rejectedExtNotChecked rej (CheckedBuiltinOp _ _ ok) = absurd (trans (sym rej) ok)
rejectedExtNotChecked rej (CheckedRustOp _ _ ok)    = absurd (trans (sym rej) ok)

-- Trace, demand, entry-state, and linked-module predicates

public export 0 TracePrefix : List Event -> List Event -> Type
TracePrefix xs ys = (rest : List Event ** xs ++ rest = ys)

public export
0 prefixRefl : (xs : List Event) -> TracePrefix xs xs
prefixRefl xs = ([] ** appendNilRightNeutral xs)

public export 0 BoundTyped : List (UOpId, Ty) -> Scope -> Type
BoundTyped bs env = (u : UOpId) -> (t : Ty) -> Elem (u, t) bs -> (v : Value t ** worth u env = Just (t ** v))

public export 0 TotalDemand : FnGraph -> List (UOpId, Ty) -> UOpId -> Type
TotalDemand fg bs u = (env : Scope) -> BoundTyped bs env -> (v : Val ** e' : Scope ** demandOne fg (S (length fg.nodes)) u env = Right (v, e'))

public export
0 ValidArgsFor : Maybe (List BlockArg) -> List Val -> Type
ValidArgsFor Nothing _ = Void
ValidArgsFor (Just ps) args = map DPair.fst args = map (.argTy) ps

public export 0 ValidArgs : FnGraph -> List Val -> Type
ValidArgs fg args = ValidArgsFor fg.rootArgs args

public export
0 ArgOwnFor : Maybe (List BlockArg) -> List Val -> Heap -> Type
ArgOwnFor Nothing _ _ = Void
ArgOwnFor (Just ps) args h = uniqueAddrsOk ps args h = True

public export
0 ArgOwnershipOk : (0 fg : FnGraph) -> (0 args : List Val) -> (0 h : Heap) -> Type
ArgOwnershipOk fg args h = ArgOwnFor fg.rootArgs args h

public export
0 OutcomeClosed : EvalOutcome -> Type
OutcomeClosed (OutReturned v h)  = (heapAddrsClosed h = True, heapTraceClosed h = True, allAddrsLive h v = True)
OutcomeClosed (OutExited _ h)    = (heapAddrsClosed h = True, heapTraceClosed h = True)
OutcomeClosed (OutCrashed _ _ h) = (heapAddrsClosed h = True, heapTraceClosed h = True)
OutcomeClosed (OutFault _ h)     = (heapAddrsClosed h = True, heapTraceClosed h = True)

public export
record ValidEntryState (0 fo : Bool) (0 sums : List (Nat, List (List Ty))) (0 plain : List Nat)
                       (0 fg : FnGraph) (0 args : List Val) (0 h : Heap) where
  constructor MkValidEntryState
  0 argsOk      : ValidArgs fg args
  0 uncountedOk : h.uncounted = plain
  0 heapOk      : validHeap fo sums plain h = True
  0 valsOk      : validVals fo sums plain h args = True
  0 ownOk       : ArgOwnershipOk fg args h

public export
0 validEntryKeys : {0 fo : Bool} -> {0 sums : List (Nat, List (List Ty))} -> {0 plain : List Nat} ->
                   {0 fg : FnGraph} -> {0 args : List Val} -> {0 h : Heap} ->
                   ValidEntryState fo sums plain fg args h -> distinctKeysBelow h.next h.objects = True
validEntryKeys (MkValidEntryState _ _ hOk _ _) = fst (splitAnd hOk)

public export
0 validEntryTraceClosed : {0 fo : Bool} -> {0 sums : List (Nat, List (List Ty))} -> {0 plain : List Nat} ->
                          {0 fg : FnGraph} -> {0 args : List Val} -> {0 h : Heap} ->
                          ValidEntryState fo sums plain fg args h -> heapTraceClosed h = True
validEntryTraceClosed (MkValidEntryState _ _ hOk _ _) = fst (splitAnd (snd (splitAnd hOk)))

0 addrMatchesAlive : {0 k : Kind} -> {0 p : Contents k -> Bool} -> {0 a : Addr k} -> {0 h : Heap} ->
                     addrMatches p a h = True -> addrAlive a h = True
addrMatchesAlive {a} {h} ok with (stateAt a h)
  _ | Right (Live _ _)  = Refl
  _ | Right (Static _)  = Refl
  _ | Right (Token _ _) = absurd ok
  _ | Right Dead        = absurd ok
  _ | Left _            = absurd ok

0 isTokenAlive : {0 a : Addr Cells} -> {0 h : Heap} ->
                 isTokenAddr a h = True -> addrAlive a h = True
isTokenAlive {a} {h} ok with (stateAt a h)
  _ | Right (Token _ _) = Refl
  _ | Right (Live _ _)  = absurd ok
  _ | Right (Static _)  = absurd ok
  _ | Right Dead        = absurd ok
  _ | Left _            = absurd ok

-- Single generalized traversal proving live addresses, empty embedded FnGraphs
-- when `fo = True`, and `fo = True => fo = False` weakening simultaneously.
0 FoOk : Bool -> List FnGraph -> Type -> Type
FoOk True  fns weak = (fns = [], weak)
FoOk False _   _    = ()

0 foNil : {0 fo : Bool} -> {0 w : Type} -> (0 wk : fo = True -> w) -> FoOk fo [] w
foNil {fo = False} _  = ()
foNil {fo = True}  wk = (Refl, wk Refl)

0 foApp : {0 fo : Bool} -> {0 xs, ys : List FnGraph} -> {0 w1, w2, w3 : Type} ->
          FoOk fo xs w1 -> FoOk fo ys w2 -> (0 f : w1 -> w2 -> w3) -> FoOk fo (xs ++ ys) w3
foApp {fo = False} _ _ _ = ()
foApp {fo = True} (ex, wx) (ey, wy) f = (rewrite ex in ey, f wx wy)

mutual
  0 validValLive : {0 fo : Bool} -> {0 sums : List (Nat, List (List Ty))} -> {0 plain : List Nat} ->
                   {0 hp : Heap} -> (v : Val) -> validVal fo sums plain hp v = True ->
                   (allAddrsLive hp v = True, FoOk fo (valFns v) (validVal False sums plain hp v = True))
  validValLive {fo} (_ ** VUnit)            _  = (Refl, foNil {fo} (\_ => Refl))
  validValLive {fo} (_ ** VBool _)          _  = (Refl, foNil {fo} (\_ => Refl))
  validValLive {fo} (_ ** VBits _ _ _)      _  = (Refl, foNil {fo} (\_ => Refl))
  validValLive {fo} (_ ** VF64 _)           _  = (Refl, foNil {fo} (\_ => Refl))
  validValLive {fo} (_ ** VF32 _)           _  = (Refl, foNil {fo} (\_ => Refl))
  validValLive {fo} (_ ** VF16 _)           _  = (Refl, foNil {fo} (\_ => Refl))
  validValLive {fo} (_ ** VBF16 _)          _  = (Refl, foNil {fo} (\_ => Refl))
  validValLive {fo} (_ ** VChar _)          _  = (Refl, foNil {fo} (\_ => Refl))
  validValLive {fo} (_ ** VFin _ _)         ok = (Refl, foNil {fo} (\_ => ok))
  validValLive {fo} (_ ** VBig _)           _  = (Refl, foNil {fo} (\_ => Refl))
  validValLive {fo} (_ ** VStr _)           _  = (Refl, foNil {fo} (\_ => Refl))
  validValLive {fo} (_ ** VBuilder _)       _  = (Refl, foNil {fo} (\_ => Refl))
  validValLive {fo = False} (_ ** VPlain _ _ vs) ok =
    (fst (validValsLive {fo = False} {hp} vs (fst (splitAnd ok))), ())
  validValLive {fo = True} (_ ** VPlain _ _ []) ok =
    (Refl, (Refl, ok))
  validValLive {fo = True} (_ ** VPlain _ _ (v :: vs)) ok =
    let (vOk, restOk) = splitAnd ok
        (vhOk, vtOk) = splitAnd vOk
        (lh, (fh, wh)) = validValLive {fo = True} {hp} v vhOk
        (lt, (ft, wt)) = validValsLive {fo = True} {hp} vs vtOk
    in (mkAnd lh lt, (rewrite fh in ft, mkAnd (mkAnd wh wt) restOk))
  validValLive {fo} (_ ** VCell _)          ok = (addrMatchesAlive ok, foNil {fo} (\_ => ok))
  validValLive {fo} (_ ** VArray OfArray _) ok = (addrMatchesAlive ok, foNil {fo} (\_ => ok))
  validValLive {fo} (_ ** VArray OfShared _) ok = (addrMatchesAlive ok, foNil {fo} (\_ => ok))
  validValLive {fo} (_ ** VArray OfRef _)   ok = (addrMatchesAlive ok, foNil {fo} (\_ => ok))
  validValLive {fo} (_ ** VArray OfBuffer _) ok = (addrMatchesAlive ok, foNil {fo} (\_ => ok))
  validValLive {fo} (_ ** VView _ _ _)      ok = (addrMatchesAlive ok, foNil {fo} (\_ => ok))
  validValLive {fo} (_ ** VHole _)          ok = (addrMatchesAlive ok, foNil {fo} (\_ => ok))
  validValLive {fo = False} (_ ** VMemo _) ok = (addrMatchesAlive ok, ())
  validValLive {fo = True}  (_ ** VMemo _) ok = absurd ok
  validValLive {fo = False} (_ ** VClosure _ _ cs) ok = (fst (validValsLive {fo = False} {hp} cs (fst (splitAnd ok))), ())
  validValLive {fo = True}  (_ ** VClosure _ _ _)  ok = absurd (snd (splitAnd ok))
  validValLive {fo} (_ ** VToken Nothing)   _  = (Refl, foNil {fo} (\_ => Refl))
  validValLive {fo} (_ ** VToken (Just _))  ok = (isTokenAlive ok, foNil {fo} (\_ => ok))

  0 validValsLive : {0 fo : Bool} -> {0 sums : List (Nat, List (List Ty))} -> {0 plain : List Nat} ->
                    {0 hp : Heap} -> (vs : List Val) -> validVals fo sums plain hp vs = True ->
                    (allAddrsLiveList hp vs = True, FoOk fo (valsFns vs) (validVals False sums plain hp vs = True))
  validValsLive {fo} [] _ = (Refl, foNil {fo} (\_ => Refl))
  validValsLive {fo} (v :: vs) ok =
    let (hOk, tOk) = splitAnd ok
        (lh, fh) = validValLive {fo} {hp} v hOk
        (lt, ft) = validValsLive {fo} {hp} vs tOk
    in (mkAnd lh lt, foApp {fo} fh ft mkAnd)

0 validFieldsLive : {0 fo : Bool} -> {0 sums : List (Nat, List (List Ty))} -> {0 plain : List Nat} ->
                    {0 hp : Heap} -> (ts : List Ty) -> (fs : List Field) ->
                    validFields fo sums plain hp ts fs = True ->
                    (allAddrsLiveList hp (map Eval.fieldToVal fs) = True,
                     FoOk fo (valsFns (map Eval.fieldToVal fs)) (validFields False sums plain hp ts fs = True))
validFieldsLive {fo} [] [] _ = (Refl, foNil {fo} (\_ => Refl))
validFieldsLive {fo} (_ :: ts) (Whole v :: fs) ok =
  let (hOk, tOk) = splitAnd ok
      (hv, ht) = splitAnd hOk
      (lh, fh) = validValLive {fo} {hp} v hv
      (lt, ft) = validFieldsLive {fo} {hp} ts fs tOk
  in (mkAnd lh lt, foApp {fo} fh ft (\wv, wf => mkAnd (mkAnd wv ht) wf))
validFieldsLive {fo = False} (_ :: ts) (Open _ :: fs) ok =
  let (hOk, tOk) = splitAnd ok
  in (mkAnd (addrMatchesAlive hOk) (fst (validFieldsLive {fo = False} {hp} ts fs tOk)), ())
validFieldsLive {fo = True} (_ :: ts) (Open _ :: fs) ok =
  let (hOk, tOk) = splitAnd ok
      (lt, (fnNil, wf)) = validFieldsLive {fo = True} {hp} ts fs tOk
  in (mkAnd (addrMatchesAlive hOk) lt, (fnNil, mkAnd hOk wf))
validFieldsLive [] (_ :: _) ok = absurd ok
validFieldsLive (_ :: _) [] ok = absurd ok

0 validContentsLive : {0 fo : Bool} -> {0 sums : List (Nat, List (List Ty))} -> {0 plain : List Nat} ->
                      {0 hp : Heap} -> {0 k : Kind} -> (c : Contents k) ->
                      validContents fo sums plain hp c = True ->
                      (allAddrsLiveList hp (children c) = True,
                       FoOk fo (contentsFns c) (validContents False sums plain hp c = True))
validContentsLive {fo} (Cell tag fs) ok with (lookupCtorTys sums tag.sumId tag.ctorId)
  _ | Nothing = absurd ok
  _ | Just ts = validFieldsLive {fo} {hp} ts fs ok
validContentsLive {fo} c@(Slots _) ok = validValsLive {fo} {hp} (children c) ok
validContentsLive {fo = False} (Delayed _ _ cs) ok = (fst (validValsLive {fo = False} {hp} cs (fst (splitAnd ok))), ())
validContentsLive {fo = True}  (Delayed _ _ _)  ok = absurd (snd (splitAnd ok))
validContentsLive {fo = False} Forcing _ = (Refl, ())
validContentsLive {fo = True}  Forcing ok = absurd ok
validContentsLive {fo = False} {k = Memos t} (Forced v) ok = (mkAnd (fst (validValLive {fo = False} {hp} (t ** v) (fst (splitAnd ok)))) Refl, ())
validContentsLive {fo = True}  {k = Memos _} (Forced _) ok = absurd (snd (splitAnd ok))
validContentsLive {fo} c@(Hole _) ok = validValsLive {fo} {hp} (children c) ok

0 validStateLive : {0 fo : Bool} -> {0 sums : List (Nat, List (List Ty))} -> {0 plain : List Nat} ->
                   {0 hp : Heap} -> {0 k : Kind} -> (s : State k) ->
                   validState fo sums plain hp s = True ->
                   (allAddrsLiveList hp (stateVals s) = True,
                    FoOk fo (rowFns s) (validState False sums plain hp s = True))
validStateLive {fo} (Live _ c)   ok = validContentsLive {fo} {hp} c ok
validStateLive {fo} (Static c)   ok = validContentsLive {fo} {hp} c ok
validStateLive {fo} (Token tag fs) ok with (lookupCtorTys sums tag.sumId tag.ctorId)
  _ | Nothing = absurd ok
  _ | Just ts = validFieldsLive {fo} {hp} ts fs ok
validStateLive {fo} {k = Cells}    Dead _ = (Refl, foNil {fo} (\_ => Refl))
validStateLive {fo} {k = Arrays _} Dead _ = (Refl, foNil {fo} (\_ => Refl))
validStateLive {fo} {k = Memos _}  Dead _ = (Refl, foNil {fo} (\_ => Refl))
validStateLive {fo} {k = Holes}    Dead _ = (Refl, foNil {fo} (\_ => Refl))

0 validRowsLive : {0 fo : Bool} -> {0 sums : List (Nat, List (List Ty))} -> {0 plain : List Nat} ->
                  {0 hp : Heap} -> (rows : List (Nat, (k : Kind ** State k))) ->
                  validRows fo sums plain hp rows = True ->
                  (rowsAddrsLive hp rows = True,
                   FoOk fo (heapFns rows) (validRows False sums plain hp rows = True))
validRowsLive {fo} [] _ = (Refl, foNil {fo} (\_ => Refl))
validRowsLive {fo} ((_, (_ ** st)) :: rest) ok =
  let (hOk, tOk) = splitAnd ok
      (lh, fh) = validStateLive {fo} {hp} st hOk
      (lt, ft) = validRowsLive {fo} {hp} rest tOk
  in (mkAnd lh lt, foApp {fo} fh ft mkAnd)

public export
0 validEntryClosed : {0 fo : Bool} -> {0 sums : List (Nat, List (List Ty))} -> {0 plain : List Nat} ->
                     {0 fg : FnGraph} -> {0 args : List Val} -> {0 h : Heap} ->
                     ValidEntryState fo sums plain fg args h -> heapAddrsClosed h = True
validEntryClosed (MkValidEntryState _ _ hOk _ _) = fst (validRowsLive h.objects (snd (splitAnd (snd (splitAnd hOk)))))

0 elemLiveClosed : {0 h : Heap} -> {0 row : (Nat, (k : Kind ** State k))} ->
                   {0 rows : List (Nat, (k : Kind ** State k))} ->
                   rowsAddrsLive h rows = True -> Elem row rows ->
                   allAddrsLiveList h (stateVals (snd (snd row))) = True
elemLiveClosed {rows = ((_, (_ ** _)) :: _)} cl Here = fst (splitAnd cl)
elemLiveClosed {rows = ((_, (_ ** _)) :: _)} cl (There p) = elemLiveClosed (snd (splitAnd cl)) p

0 stateAtLiveClosed : {0 k : Kind} -> {0 a : Addr k} -> {0 h : Heap} -> {0 s : State k} ->
                      heapAddrsClosed h = True -> stateAt a h = Right s -> allAddrsLiveList h (stateVals s) = True
stateAtLiveClosed cl eq = elemLiveClosed cl (rowAtToElem h.objects eq)

public export
0 RootParamSpecs : FnGraph -> Maybe (List (Ty, OwnershipMode))
RootParamSpecs fg = map (map UOp.Arena.argSpec) fg.rootArgs

export
0 rootArgsEqToSpecs : {0 f1, f2 : FnGraph} -> f2.rootArgs = f1.rootArgs -> RootParamSpecs f2 = RootParamSpecs f1
rootArgsEqToSpecs eq = cong (map (map UOp.Arena.argSpec)) eq

0 maybeMapFromMaybe : (f : a -> b) -> (m : Maybe (List a)) ->
                      maybe [] (map f) m = fromMaybe [] (map (map f) m)
maybeMapFromMaybe _ Nothing  = Refl
maybeMapFromMaybe _ (Just _) = Refl

export
0 rootSpecsEqToParams : {0 f1, f2 : FnGraph} -> RootParamSpecs f2 = RootParamSpecs f1 -> f2.params = f1.params
rootSpecsEqToParams {f1} {f2} eq =
  trans (maybeMapFromMaybe UOp.Arena.argSpec f2.rootArgs)
        (trans (cong (fromMaybe []) eq)
               (sym (maybeMapFromMaybe UOp.Arena.argSpec f1.rootArgs)))

0 maybeParamsBridge : (a1, a2 : Maybe (List BlockArg)) ->
                      isJust a1 = True -> isJust a2 = True ->
                      maybe [] (map UOp.Arena.argSpec) a2 = maybe [] (map UOp.Arena.argSpec) a1 ->
                      map (map UOp.Arena.argSpec) a2 = map (map UOp.Arena.argSpec) a1
maybeParamsBridge Nothing  _        r1 _  _  = absurd r1
maybeParamsBridge (Just _) Nothing  _  r2 _  = absurd r2
maybeParamsBridge (Just _) (Just _) _  _  eq = cong Just eq

export
0 rootParamsBridge : {0 f1, f2 : FnGraph} ->
                     (0 r1 : isJust f1.rootArgs = True) ->
                     (0 r2 : isJust f2.rootArgs = True) ->
                     f2.params = f1.params ->
                     RootParamSpecs f2 = RootParamSpecs f1
rootParamsBridge {f1} {f2} r1 r2 eq = maybeParamsBridge f1.rootArgs f2.rootArgs r1 r2 eq

0 consInj : {0 a : Type} -> {0 x, y : a} -> {0 xs, ys : List a} -> x :: xs = y :: ys -> (x = y, xs = ys)
consInj Refl = (Refl, Refl)

0 mapArgTyFromSpecs : (ps1, ps2 : List BlockArg) ->
                      map UOp.Arena.argSpec ps2 = map UOp.Arena.argSpec ps1 ->
                      map (.argTy) ps2 = map (.argTy) ps1
mapArgTyFromSpecs [] [] _ = Refl
mapArgTyFromSpecs (p1 :: ps1) (p2 :: ps2) eq =
  let (hd, tl) = consInj eq
  in cong2 (::) (cong Builtin.fst hd) (mapArgTyFromSpecs ps1 ps2 tl)
mapArgTyFromSpecs [] (_ :: _) eq = absurd eq
mapArgTyFromSpecs (_ :: _) [] eq = absurd eq

0 boolAndRightCong : (a : Bool) -> (b, c : Bool) -> b = c -> (a && b) = (a && c)
boolAndRightCong True  _ _ eq = eq
boolAndRightCong False _ _ _  = Refl

0 uniqueAddrsOkFromSpecs : (ps1, ps2 : List BlockArg) -> (args : List Val) -> (h : Heap) ->
                           (seenAll, seenStrict : List Nat) ->
                           map UOp.Arena.argSpec ps2 = map UOp.Arena.argSpec ps1 ->
                           uniqueAddrsOkGo ps1 args h seenAll seenStrict = uniqueAddrsOkGo ps2 args h seenAll seenStrict
uniqueAddrsOkFromSpecs [] [] [] _ _ _ _ = Refl
uniqueAddrsOkFromSpecs [] [] (_ :: _) _ _ _ _ = Refl
uniqueAddrsOkFromSpecs (p1 :: ps1) (p2 :: ps2) [] _ _ _ _ = Refl
uniqueAddrsOkFromSpecs (MkBlockArg _ _ Unique :: ps1) (MkBlockArg _ _ Unique :: ps2) (v :: vs) h sa ss eq =
  boolAndRightCong (disjointNats (linearAddrs v) sa) _ _ $
    boolAndRightCong (allUniqueCredit v h && disjointNats (ownedAddrs v) sa) _ _ $
      uniqueAddrsOkFromSpecs ps1 ps2 vs h (ownedAddrs v ++ sa) (ownedAddrs v ++ linearAddrs v ++ ss) (snd (consInj eq))
uniqueAddrsOkFromSpecs (MkBlockArg _ _ Owned :: ps1) (MkBlockArg _ _ Owned :: ps2) (v :: vs) h sa ss eq =
  boolAndRightCong (disjointNats (linearAddrs v) sa) _ _ $
    boolAndRightCong (disjointNats (ownedAddrs v) ss) _ _ $
      uniqueAddrsOkFromSpecs ps1 ps2 vs h (ownedAddrs v ++ sa) (linearAddrs v ++ ss) (snd (consInj eq))
uniqueAddrsOkFromSpecs (MkBlockArg _ _ Borrow :: ps1) (MkBlockArg _ _ Borrow :: ps2) (v :: vs) h sa ss eq =
  boolAndRightCong (disjointNats (linearAddrs v) sa) _ _ $
    boolAndRightCong (disjointNats (ownedAddrs v) ss) _ _ $
      uniqueAddrsOkFromSpecs ps1 ps2 vs h (ownedAddrs v ++ sa) (linearAddrs v ++ ss) (snd (consInj eq))
uniqueAddrsOkFromSpecs (MkBlockArg _ _ Unique :: _) (MkBlockArg _ _ Owned :: _)  (_ :: _) _ _ _ eq = case cong Builtin.snd (fst (consInj eq)) of Refl impossible
uniqueAddrsOkFromSpecs (MkBlockArg _ _ Unique :: _) (MkBlockArg _ _ Borrow :: _) (_ :: _) _ _ _ eq = case cong Builtin.snd (fst (consInj eq)) of Refl impossible
uniqueAddrsOkFromSpecs (MkBlockArg _ _ Owned :: _)  (MkBlockArg _ _ Unique :: _) (_ :: _) _ _ _ eq = case cong Builtin.snd (fst (consInj eq)) of Refl impossible
uniqueAddrsOkFromSpecs (MkBlockArg _ _ Owned :: _)  (MkBlockArg _ _ Borrow :: _) (_ :: _) _ _ _ eq = case cong Builtin.snd (fst (consInj eq)) of Refl impossible
uniqueAddrsOkFromSpecs (MkBlockArg _ _ Borrow :: _) (MkBlockArg _ _ Unique :: _) (_ :: _) _ _ _ eq = case cong Builtin.snd (fst (consInj eq)) of Refl impossible
uniqueAddrsOkFromSpecs (MkBlockArg _ _ Borrow :: _) (MkBlockArg _ _ Owned :: _)  (_ :: _) _ _ _ eq = case cong Builtin.snd (fst (consInj eq)) of Refl impossible
uniqueAddrsOkFromSpecs [] (_ :: _) _ _ _ _ eq = absurd eq
uniqueAddrsOkFromSpecs (_ :: _) [] _ _ _ _ eq = absurd eq

0 validArgsForFromSpecs : {0 a1, a2 : Maybe (List BlockArg)} -> {0 args : List Val} ->
                          map (map UOp.Arena.argSpec) a2 = map (map UOp.Arena.argSpec) a1 ->
                          ValidArgsFor a1 args -> ValidArgsFor a2 args
validArgsForFromSpecs {a1 = Nothing} {a2 = Nothing} _ ok = ok
validArgsForFromSpecs {a1 = Just _} {a2 = Nothing} eq _ = absurd eq
validArgsForFromSpecs {a1 = Nothing} {a2 = Just _} eq _ = absurd eq
validArgsForFromSpecs {a1 = Just ps1} {a2 = Just ps2} eq ok =
  trans ok (sym (mapArgTyFromSpecs ps1 ps2 (justInj eq)))

0 argOwnForFromSpecs : {0 a1, a2 : Maybe (List BlockArg)} -> {0 args : List Val} -> {0 h : Heap} ->
                       map (map UOp.Arena.argSpec) a2 = map (map UOp.Arena.argSpec) a1 ->
                       ArgOwnFor a1 args h -> ArgOwnFor a2 args h
argOwnForFromSpecs {a1 = Nothing} {a2 = Nothing} _ ok = ok
argOwnForFromSpecs {a1 = Just _} {a2 = Nothing} eq _ = absurd eq
argOwnForFromSpecs {a1 = Nothing} {a2 = Just _} eq _ = absurd eq
argOwnForFromSpecs {a1 = Just ps1} {a2 = Just ps2} eq ok =
  trans (sym (uniqueAddrsOkFromSpecs ps1 ps2 args h [] [] (justInj eq))) ok

export
0 transportValidEntry : {0 fo : Bool} -> {0 s1, s2 : List (Nat, List (List Ty))} -> {0 plain : List Nat} ->
                        {0 f1, f2 : FnGraph} -> {0 args : List Val} -> {0 h : Heap} ->
                        (0 sumsEq : s2 = s1) -> (0 specsEq : RootParamSpecs f2 = RootParamSpecs f1) ->
                        ValidEntryState fo s1 plain f1 args h -> ValidEntryState fo s2 plain f2 args h
transportValidEntry Refl specsEq (MkValidEntryState aOk uOk hOk vOk oOk) =
  MkValidEntryState (validArgsForFromSpecs specsEq aOk) uOk hOk vOk (argOwnForFromSpecs specsEq oOk)

-- Legal boundary oracle and linked-module entry predicates

public export
0 ValidOracleRes : (op : OpaqueOp) -> (retTy : Ty) -> (h : Heap) -> Either EvalStop (Value retTy, Heap) -> Type
ValidOracleRes _ retTy h (Right (v, h')) =
  (heapAddrsClosed h' = True, heapTraceClosed h' = True, allAddrsLive h' (retTy ** v) = True,
   h'.frames = h.frames, h'.uncounted = h.uncounted, TracePrefix (heapTrace h) (heapTrace h'))
ValidOracleRes op _ h (Left (StopExited _ h')) =
  ((opaqueEffects op).exit = True, heapAddrsClosed h' = True, heapTraceClosed h' = True, TracePrefix (heapTrace h) (heapTrace h'))
ValidOracleRes op _ h (Left (StopCrashed _ _ h')) =
  ((opaqueEffects op).crash = True, heapAddrsClosed h' = True, heapTraceClosed h' = True, TracePrefix (heapTrace h) (heapTrace h'))
ValidOracleRes _ _ _ (Left (StopFault _ _)) = Void

public export
0 LegalEntry : (0 mod : UIRModule) -> (0 plain : List Nat) -> (0 fg : FnGraph) -> (0 args : List Val) -> (0 h : Heap) -> Type
LegalEntry mod plain fg args h =
  (Elem fg mod.fns, ValidEntryState False mod.sums plain fg args h, All (\f => Elem f mod.fns) (valsFns args ++ heapFns h.objects))

public export
0 RootEntryOk : (0 plain : List Nat) -> (0 m : UIRModule) -> (0 fg : FnGraph) -> (0 args : List Val) -> (0 h : Heap) -> Type
RootEntryOk plain m fg args h =
  (h.frames = [], ValidEntryState True m.sums plain fg args h)

export
0 rootEntryToLegal : {0 plain : List Nat} -> {0 m : UIRModule} -> {0 fg : FnGraph} ->
                     {0 args : List Val} -> {0 h : Heap} ->
                     Elem fg m.fns -> RootEntryOk plain m fg args h -> LegalEntry m plain fg args h
rootEntryToLegal el (_, MkValidEntryState aOk uOk hOk vOk oOk) =
  let (dk, rest) = splitAnd hOk
      (tc, vr) = splitAnd rest
      (_, (hfNil, vrF)) = validRowsLive {fo = True} h.objects vr
      (_, (vfNil, vvF)) = validValsLive {fo = True} args vOk
  in ( el
     , MkValidEntryState aOk uOk (mkAnd dk (mkAnd tc vrF)) vvF oOk
     , rewrite vfNil in rewrite hfNil in [] )

public export
data ActualCallEdge : (0 oracle : HostOracle) -> (0 mod : UIRModule) ->
                      (0 caller, callee : FnGraph) -> (0 callArgs : List Val) -> (0 h : Heap) -> Type where
  DirectEdge : (0 inM : Elem caller mod.fns) -> (0 inM' : Elem callee mod.fns) ->
               (0 nd : UOpNode) -> (0 inN : Elem nd caller.nodes) ->
               (0 ops : List Val) -> (0 h0 : Heap) ->
               (0 cont : Val -> Heap -> Either EvalStop (Value nd.ty, Heap)) ->
               (0 step : nextWith oracle mod.fns caller nd ops h0 = Apart callee callee.root callArgs h cont) ->
               ActualCallEdge oracle mod caller callee callArgs h
  TailEdge   : (0 inM : Elem caller mod.fns) -> (0 inM' : Elem callee mod.fns) ->
               (0 nd : UOpNode) -> (0 inN : Elem nd caller.nodes) ->
               (0 stop : EvalStop) ->
               (0 step : nextWith oracle mod.fns caller nd callArgs h = Leaves stop (Become callee)) ->
               ActualCallEdge oracle mod caller callee callArgs h

public export
record LinkedMod (0 ph : Phase) (0 imports : RustRegistry) (0 plain : List Nat) where
  constructor MkLinkedMod
  mod      : UIRModule
  0 linked : LinkedProof ph imports mod

-- Unified observational relation (exact scalars, live-heap address bijection)

public export
data All2 : {0 a, b : Type} -> (0 r : a -> b -> Type) -> List a -> List b -> Type where
  Nil2  : All2 r [] []
  Cons2 : {0 x : a} -> {0 y : b} -> r x y -> All2 r xs ys -> All2 r (x :: xs) (y :: ys)

0 all2Sym : {0 a : Type} -> {0 r1, r2 : a -> a -> Type} -> {0 xs, ys : List a} ->
            ({0 x, y : a} -> r1 x y -> r2 y x) -> All2 r1 xs ys -> All2 r2 ys xs
all2Sym _ Nil2 = Nil2
all2Sym f (Cons2 p ps) = Cons2 (f p) (all2Sym f ps)

0 all2Trans : {0 a : Type} -> {0 r1, r2, r3 : a -> a -> Type} -> {0 xs, ys, zs : List a} ->
              ({0 x, y, z : a} -> r1 x y -> r2 y z -> r3 x z) ->
              All2 r1 xs ys -> All2 r2 ys zs -> All2 r3 xs zs
all2Trans _ Nil2 Nil2 = Nil2
all2Trans f (Cons2 p ps) (Cons2 q qs) = Cons2 (f p q) (all2Trans f ps qs)

0 all2SplitAppend : {0 a : Type} -> {0 r : a -> a -> Type} -> {0 xs, ys, zs : List a} ->
                    All2 r (xs ++ ys) zs ->
                    (p : List a ** q : List a ** (All2 r xs p, All2 r ys q, p ++ q = zs))
all2SplitAppend {xs = []} al = ([] ** zs ** (Nil2, al, Refl))
all2SplitAppend {xs = (_ :: xs')} (Cons2 {y} h t) =
  let (p ** q ** (hp, hq, eq)) = all2SplitAppend {xs = xs'} t
  in (y :: p ** q ** (Cons2 h hp, hq, cong (y ::) eq))

public export
record AddrRel where
  constructor MkAddrRel
  0 rel : {0 k : Kind} -> Addr k -> Addr k -> Type

public export
symAddrRel : AddrRel -> AddrRel
symAddrRel r = MkAddrRel (\a, b => r.rel b a)

public export
compAddrRel : AddrRel -> AddrRel -> AddrRel
compAddrRel r1 r2 = MkAddrRel (\a, c => (b : Addr _ ** (r1.rel a b, r2.rel b c)))

public export
presentAddrRel : Heap -> AddrRel
presentAddrRel h = MkAddrRel (\a, b => (a = b, addrPresent a h = True))

export
Uninhabited (the Val (TBool ** VBool True) = (TBool ** VBool False)) where
  uninhabited Refl impossible

export
Uninhabited (the Val (TBool ** VBool False) = (TBool ** VBool True)) where
  uninhabited Refl impossible

mutual
  public export
  data ObsVal : (0 bij : AddrRel) -> Val -> Val -> Type where
    ObsScalar  : (0 plain : isPlainVal v1 = True) -> (0 eq : v1 = v2) -> ObsVal bij v1 v2
    ObsPlain   : ObsVals bij xs ys -> ObsVal bij (TSum s ** VPlain s c xs) (TSum s ** VPlain s c ys)
    ObsCell    : {0 a, b : Addr Cells} -> bij.rel a b -> ObsVal bij (TSum s ** VCell a) (TSum s ** VCell b)
    ObsArray   : {0 t, e : Ty} -> {0 r : Row t e} -> {0 a, b : Addr (Arrays e)} -> bij.rel a b -> ObsVal bij (t ** VArray {e} r a) (t ** VArray {e} r b)
    ObsView    : {0 e : Ty} -> {0 a, b : Addr (Arrays e)} -> bij.rel a b -> ObsVal bij (TArray n e ** VView a off axes) (TArray n e ** VView b off axes)
    ObsHole    : {0 a, b : Addr Holes} -> bij.rel a b -> ObsVal bij (THolePtr t ** VHole a) (THolePtr t ** VHole b)
    ObsMemo    : {0 t : Ty} -> {0 a, b : Addr (Memos t)} -> bij.rel a b -> ObsVal bij (TMemo t ** VMemo a) (TMemo t ** VMemo b)
    ObsClos    : ObsVals bij xs ys -> ObsVal bij (TClosure c ** VClosure fg r xs) (TClosure c ** VClosure fg r ys)
    ObsTokNull : ObsVal bij (TReuseTok ** VToken Nothing) (TReuseTok ** VToken Nothing)
    ObsTok     : {0 a, b : Addr Cells} -> bij.rel a b -> ObsVal bij (TReuseTok ** VToken (Just a)) (TReuseTok ** VToken (Just b))

  public export
  data ObsVals : (0 bij : AddrRel) -> List Val -> List Val -> Type where
    OVNil  : ObsVals bij [] []
    OVCons : ObsVal bij x y -> ObsVals bij xs ys -> ObsVals bij (x :: xs) (y :: ys)

public export
data ObsField : (0 bij : AddrRel) -> Field -> Field -> Type where
  OFWhole : ObsVal bij v1 v2 -> ObsField bij (Whole v1) (Whole v2)
  OFOpen  : {0 a, b : Addr Holes} -> bij.rel a b -> ObsField bij (Open a) (Open b)

public export
data ObsSlot : (0 bij : AddrRel) -> ArraySlot e -> ArraySlot e -> Type where
  OSVal : ObsVal bij (e ** v1) (e ** v2) -> ObsSlot bij (SlotVal v1) (SlotVal v2)
  OSVac : ObsSlot bij SlotVacated SlotVacated

public export
data ObsContents : (0 bij : AddrRel) -> Contents k -> Contents k -> Type where
  OCCell    : All2 (ObsField bij) fs1 fs2 -> ObsContents bij (Cell tag fs1) (Cell tag fs2)
  OCSlots   : All2 (ObsSlot bij) s1 s2 -> ObsContents bij (Slots s1) (Slots s2)
  OCDelayed : ObsVals bij c1 c2 -> ObsContents bij (Delayed fg r c1) (Delayed fg r c2)
  OCForcing : ObsContents bij Forcing Forcing
  OCForced  : ObsVal bij (t ** v1) (t ** v2) -> ObsContents bij (Forced {t} v1) (Forced {t} v2)
  OCHoleN   : ObsContents bij (Hole Nothing) (Hole Nothing)
  OCHoleJ   : ObsVal bij v1 v2 -> ObsContents bij (Hole (Just v1)) (Hole (Just v2))

public export
data ObsState : (0 bij : AddrRel) -> State k -> State k -> Type where
  OStLive   : ObsContents bij c1 c2 -> ObsState bij (Live extra c1) (Live extra c2)
  OStStatic : ObsContents bij c1 c2 -> ObsState bij (Static c1) (Static c2)
  OStToken  : All2 (ObsField bij) fs1 fs2 -> ObsState bij (Token tag fs1) (Token tag fs2)
  OStDead   : ObsState bij Dead Dead

public export
data ObsEvent : (0 bij : AddrRel) -> Event -> Event -> Type where
  OEvStdout    : (s : String) -> ObsEvent bij (EvStdout s) (EvStdout s)
  OEvExit      : (c : Int) -> ObsEvent bij (EvExit c) (EvExit c)
  OEvCrash     : (c : CrashCause) -> (l : Loc) -> ObsEvent bij (EvCrash c l) (EvCrash c l)
  OEvCrashMsg  : (l : Loc) -> (m : String) -> ObsEvent bij (EvCrashMsg l m) (EvCrashMsg l m)
  OEvCrashExit : (l : Loc) -> (n : Integer) -> ObsEvent bij (EvCrashExit l n) (EvCrashExit l n)
  OEvOpaque    : ObsVals bij a1 a2 -> ObsEvent bij (EvOpaque op a1 ty) (EvOpaque op a2 ty)

public export
record StateBij (0 bij : AddrRel) (0 h1, h2 : Heap) where
  constructor MkStateBij
  0 func   : {0 k : Kind} -> {0 a, b, c : Addr k} -> bij.rel a b -> bij.rel a c -> b = c
  0 inj    : {0 k : Kind} -> {0 a, b, c : Addr k} -> bij.rel a c -> bij.rel b c -> a = b
  0 objsOk : {0 k : Kind} -> {0 a, b : Addr k} -> bij.rel a b ->
             (s1 : State k ** s2 : State k ** (stateAt a h1 = Right s1, stateAt b h2 = Right s2, ObsState bij s1 s2))

public export
record HeapEquiv (0 bij : AddrRel) (0 h1, h2 : Heap) where
  constructor MkHeapEquiv
  0 func     : {0 k : Kind} -> {0 a, b, c : Addr k} -> bij.rel a b -> bij.rel a c -> b = c
  0 inj      : {0 k : Kind} -> {0 a, b, c : Addr k} -> bij.rel a c -> bij.rel b c -> a = b
  0 traceEq  : All2 (ObsEvent bij) (heapTrace h1) (heapTrace h2)
  0 liveEq   : h1.liveAllocCount = h2.liveAllocCount
  0 framesEq : length h1.frames = length h2.frames
  0 objsOk   : {0 k : Kind} -> {0 a, b : Addr k} -> bij.rel a b ->
               (s1 : State k ** s2 : State k ** (stateAt a h1 = Right s1, stateAt b h2 = Right s2, ObsState bij s1 s2))
  0 leftCov  : {0 k : Kind} -> {0 a : Addr k} -> {0 s : State k} -> stateAt a h1 = Right s -> held s = True -> (b : Addr k ** bij.rel a b)
  0 rightCov : {0 k : Kind} -> {0 b : Addr k} -> {0 s : State k} -> stateAt b h2 = Right s -> held s = True -> (a : Addr k ** bij.rel a b)

public export
0 heapEquivToStateBij : {0 bij : AddrRel} -> {0 h1, h2 : Heap} -> HeapEquiv bij h1 h2 -> StateBij bij h1 h2
heapEquivToStateBij he = MkStateBij he.func he.inj he.objsOk

0 statePresentWitness : {0 k : Kind} -> {0 e : Either MachineFault (State k)} ->
                        statePresent e = True -> (s : State k ** e = Right s)
statePresentWitness {e = Right s} _ = (s ** Refl)
statePresentWitness {e = Left _} ok = absurd ok

0 heldImpliesAlive : {0 k : Kind} -> {0 a : Addr k} -> {0 s : State k} -> {0 h : Heap} ->
                     stateAt a h = Right s -> held s = True -> addrAlive a h = True
heldImpliesAlive {s = Live _ _} eq _   = rewrite eq in Refl
heldImpliesAlive {s = Static _} _ hd   = absurd hd
heldImpliesAlive {s = Token _ _} eq _  = rewrite eq in Refl
heldImpliesAlive {s = Dead} _ hd       = absurd hd

0 obsStateHeld : {0 bij : AddrRel} -> {0 k : Kind} -> {0 s1, s2 : State k} ->
                 ObsState bij s1 s2 -> held s1 = held s2
obsStateHeld (OStLive _)   = Refl
obsStateHeld (OStStatic _) = Refl
obsStateHeld (OStToken _)  = Refl
obsStateHeld OStDead       = Refl

0 notPlainArr : {0 t, e : Ty} -> {0 r : Row t e} -> {0 a : Addr (Arrays e)} ->
                isPlainVal (t ** VArray {e} r a) = True -> Void
notPlainArr {r = OfArray} eq  = absurd eq
notPlainArr {r = OfShared} eq = absurd eq
notPlainArr {r = OfRef} eq    = absurd eq
notPlainArr {r = OfBuffer} eq = absurd eq

-- Single unified `obsValRefl` parameterized by `allowDead` (eliminates `allLiveImpliesPresent`).
mutual
  export
  0 obsValRefl : (ad : Bool) -> {0 h : Heap} -> (v : Val) -> allAddrsAt ad h v = True -> ObsVal (presentAddrRel h) v v
  obsValRefl _ (_ ** VUnit)            _  = ObsScalar Refl Refl
  obsValRefl _ (_ ** VBool _)          _  = ObsScalar Refl Refl
  obsValRefl _ (_ ** VBits _ _ _)      _  = ObsScalar Refl Refl
  obsValRefl _ (_ ** VF64 _)           _  = ObsScalar Refl Refl
  obsValRefl _ (_ ** VF32 _)           _  = ObsScalar Refl Refl
  obsValRefl _ (_ ** VF16 _)           _  = ObsScalar Refl Refl
  obsValRefl _ (_ ** VBF16 _)          _  = ObsScalar Refl Refl
  obsValRefl _ (_ ** VChar _)          _  = ObsScalar Refl Refl
  obsValRefl _ (_ ** VFin _ _)         _  = ObsScalar Refl Refl
  obsValRefl _ (_ ** VBig _)           _  = ObsScalar Refl Refl
  obsValRefl _ (_ ** VStr _)           _  = ObsScalar Refl Refl
  obsValRefl _ (_ ** VBuilder _)       _  = ObsScalar Refl Refl
  obsValRefl ad (_ ** VPlain _ _ vs)   ok = ObsPlain (obsValsRefl ad vs ok)
  obsValRefl ad (_ ** VCell _)         ok = ObsCell (Refl, addrOkPresent ad ok)
  obsValRefl ad (_ ** VArray OfArray _)  ok = ObsArray (Refl, addrOkPresent ad ok)
  obsValRefl ad (_ ** VArray OfShared _) ok = ObsArray (Refl, addrOkPresent ad ok)
  obsValRefl ad (_ ** VArray OfRef _)    ok = ObsArray (Refl, addrOkPresent ad ok)
  obsValRefl ad (_ ** VArray OfBuffer _) ok = ObsArray (Refl, addrOkPresent ad ok)
  obsValRefl ad (_ ** VView _ _ _)     ok = ObsView (Refl, addrOkPresent ad ok)
  obsValRefl ad (_ ** VHole _)         ok = ObsHole (Refl, addrOkPresent ad ok)
  obsValRefl ad (_ ** VMemo _)         ok = ObsMemo (Refl, addrOkPresent ad ok)
  obsValRefl ad (_ ** VClosure _ _ cs) ok = ObsClos (obsValsRefl ad cs ok)
  obsValRefl _ (_ ** VToken Nothing)   _  = ObsTokNull
  obsValRefl ad (_ ** VToken (Just _)) ok = ObsTok (Refl, addrOkPresent ad ok)

  export
  0 obsValsRefl : (ad : Bool) -> {0 h : Heap} -> (vs : List Val) -> allAddrsAtList ad h vs = True -> ObsVals (presentAddrRel h) vs vs
  obsValsRefl _ [] _ = OVNil
  obsValsRefl ad (v :: vs) ok = let (hOk, tOk) = splitAnd ok in OVCons (obsValRefl ad v hOk) (obsValsRefl ad vs tOk)

0 obsEventReflPresent : {0 h : Heap} -> (e : Event) -> eventAddrsPresent h e = True -> ObsEvent (presentAddrRel h) e e
obsEventReflPresent (EvStdout s) _       = OEvStdout s
obsEventReflPresent (EvExit c) _         = OEvExit c
obsEventReflPresent (EvCrash c l) _      = OEvCrash c l
obsEventReflPresent (EvCrashMsg l m) _   = OEvCrashMsg l m
obsEventReflPresent (EvCrashExit l n) _  = OEvCrashExit l n
obsEventReflPresent (EvOpaque _ vs _) ok = OEvOpaque (obsValsRefl True vs ok)

0 obsEventsReflPresent : {0 h : Heap} -> (es : List Event) -> eventsAddrsPresent h es = True -> All2 (ObsEvent (presentAddrRel h)) es es
obsEventsReflPresent [] _ = Nil2
obsEventsReflPresent (e :: es) ok =
  let (hOk, tOk) = splitAnd ok in Cons2 (obsEventReflPresent e hOk) (obsEventsReflPresent es tOk)

0 eventsPresentRev : {0 h : Heap} -> (xs, acc : List Event) ->
                     eventsAddrsPresent h xs = True -> eventsAddrsPresent h acc = True ->
                     eventsAddrsPresent h (reverseOnto acc xs) = True
eventsPresentRev [] _ _ accOk = accOk
eventsPresentRev (x :: xs) acc xsOk accOk =
  let (hOk, tOk) = splitAnd xsOk
  in eventsPresentRev xs (x :: acc) tOk (mkAnd hOk accOk)

0 obsTraceReflPresent : (h : Heap) -> (0 clT : heapTraceClosed h = True) ->
                        All2 (ObsEvent (presentAddrRel h)) (heapTrace h) (heapTrace h)
obsTraceReflPresent h clT = obsEventsReflPresent (reverse h.traceRev) (eventsPresentRev h.traceRev [] clT Refl)

0 obsFieldsReflPresent : {0 h : Heap} -> (fs : List Field) ->
                         allAddrsLiveList h (map Eval.fieldToVal fs) = True ->
                         All2 (ObsField (presentAddrRel h)) fs fs
obsFieldsReflPresent [] _ = Nil2
obsFieldsReflPresent (Whole v :: fs) ok =
  let (hOk, tOk) = splitAnd ok in Cons2 (OFWhole (obsValRefl False v hOk)) (obsFieldsReflPresent fs tOk)
obsFieldsReflPresent (Open _ :: fs) ok =
  let (hOk, tOk) = splitAnd ok in Cons2 (OFOpen (Refl, aliveImpliesPresent hOk)) (obsFieldsReflPresent fs tOk)

0 obsSlotsReflPresent : {0 h : Heap} -> {0 e : Ty} -> (ss : List (ArraySlot e)) ->
                        allAddrsLiveList h (mapMaybe (Eval.slotToVal {e}) ss) = True ->
                        All2 (ObsSlot (presentAddrRel h)) ss ss
obsSlotsReflPresent [] _ = Nil2
obsSlotsReflPresent (SlotVacated :: ss) ok = Cons2 OSVac (obsSlotsReflPresent ss ok)
obsSlotsReflPresent (SlotVal v :: ss) ok =
  let (hOk, tOk) = splitAnd ok in Cons2 (OSVal (obsValRefl False (e ** v) hOk)) (obsSlotsReflPresent ss tOk)

0 obsContentsReflPresent : {0 h : Heap} -> {0 k : Kind} -> (c : Contents k) ->
                           allAddrsLiveList h (children c) = True -> ObsContents (presentAddrRel h) c c
obsContentsReflPresent (Cell _ fs) ok               = OCCell (obsFieldsReflPresent fs ok)
obsContentsReflPresent {k = Arrays e} (Slots ss) ok = OCSlots (obsSlotsReflPresent {e} ss ok)
obsContentsReflPresent (Delayed _ _ cs) ok          = OCDelayed (obsValsRefl False cs ok)
obsContentsReflPresent Forcing _                    = OCForcing
obsContentsReflPresent {k = Memos t} (Forced v) ok  = OCForced (obsValRefl False (t ** v) (fst (splitAnd ok)))
obsContentsReflPresent (Hole Nothing) _             = OCHoleN
obsContentsReflPresent (Hole (Just v)) ok           = OCHoleJ (obsValRefl False v (fst (splitAnd ok)))

0 obsStateReflPresent : {0 h : Heap} -> {0 k : Kind} -> (s : State k) ->
                        allAddrsLiveList h (stateVals s) = True -> ObsState (presentAddrRel h) s s
obsStateReflPresent (Live _ c) ok   = OStLive (obsContentsReflPresent c ok)
obsStateReflPresent (Static c) ok   = OStStatic (obsContentsReflPresent c ok)
obsStateReflPresent (Token _ fs) ok = OStToken (obsFieldsReflPresent fs ok)
obsStateReflPresent Dead _          = OStDead

export
0 stateBijRefl : (h : Heap) -> (0 cl : heapAddrsClosed h = True) -> StateBij (presentAddrRel h) h h
stateBijRefl h cl =
  MkStateBij
    (\(p, _), (q, _) => trans (sym p) q)
    (\(p, _), (q, _) => trans p (sym q))
    (\(eq, pres) =>
      case eq of
        Refl => let (s ** eA) = statePresentWitness pres
                in (s ** s ** (eA, eA, obsStateReflPresent s (stateAtLiveClosed cl eA))))

export
0 heapEquivRefl : (h : Heap) -> (0 cl : heapAddrsClosed h = True) -> (0 clT : heapTraceClosed h = True) ->
                  HeapEquiv (presentAddrRel h) h h
heapEquivRefl h cl clT =
  let sb = stateBijRefl h cl
  in MkHeapEquiv sb.func sb.inj (obsTraceReflPresent h clT) Refl Refl sb.objsOk
       (\eq, hd => (_ ** (Refl, aliveImpliesPresent (heldImpliesAlive eq hd))))
       (\eq, hd => (_ ** (Refl, aliveImpliesPresent (heldImpliesAlive eq hd))))

0 rowAtFreshNeq : {0 k, k0 : Kind} -> (a : Addr k) -> (n : Nat) -> (st : State k0) ->
                  (rows : List (Nat, (j : Kind ** State j))) ->
                  (0 neq : (a.number == n) = False) ->
                  rowAt a ((n, (k0 ** st)) :: rows) = rowAt a rows
rowAtFreshNeq a n st rows neq =
  cong (lookupToRow a) (the (lookup a.number ((n, (k0 ** st)) :: rows) = lookup a.number rows) (rewrite neq in Refl))

||| Reusable equivalence across allocating & immediately freeing a fresh `Dead` slot.
export
0 heapEquivFreshDead : (h : Heap) -> (0 cl : heapAddrsClosed h = True) ->
                       (0 clT : heapTraceClosed h = True) ->
                       (0 keys : distinctKeysBelow h.next h.objects = True) ->
                       {0 k0 : Kind} ->
                       HeapEquiv (presentAddrRel h) h ({ next $= S, objects $= ((h.next, (k0 ** Dead)) ::) } h)
heapEquivFreshDead (MkHeap next objs cafs frames tr al rc unc) cl clT keys {k0} =
  let he = heapEquivRefl (MkHeap next objs cafs frames tr al rc unc) cl clT
      0 below = fst (splitAnd keys)
      0 checkRight : {0 k : Kind} -> (b : Addr k) -> (s : State k) ->
                     stateAt b (MkHeap (S next) ((next, (k0 ** Dead)) :: objs) cafs frames tr al rc unc) = Right s ->
                     held s = True -> (a : Addr k ** (a = b, addrPresent a (MkHeap next objs cafs frames tr al rc unc) = True))
      checkRight {k} b s eB hd with (b.number == next)
        _ | True =
          let 0 (Refl ** sEq) = headRowEq (sameKind k0 k) eB
          in absurd (replace {p = \x => held x = True} (sym sEq) hd)
        _ | False =
          (b ** (Refl, aliveImpliesPresent {h = MkHeap next objs cafs frames tr al rc unc} (heldImpliesAlive {h = MkHeap next objs cafs frames tr al rc unc} eB hd)))
  in MkHeapEquiv he.func he.inj he.traceEq Refl Refl
       (\r@(eq, _) => case eq of
         Refl => let (s1 ** s2 ** (eA, eB, st)) = he.objsOk r
                     0 neq = ltNotEq _ next (elemKeyLt below (rowAtToElem objs eA))
                 in (s1 ** s2 ** (eA, trans (rowAtFreshNeq _ next Dead objs neq) eB, st)))
       he.leftCov
       (\eB, hd => checkRight _ _ eB hd)

mutual
  export
  0 obsValSym : {0 bij : AddrRel} -> {0 v1, v2 : Val} -> ObsVal bij v1 v2 -> ObsVal (symAddrRel bij) v2 v1
  obsValSym (ObsScalar p eq) = rewrite sym eq in ObsScalar p Refl
  obsValSym (ObsPlain xs)    = ObsPlain (obsValsSym xs)
  obsValSym (ObsCell r)      = ObsCell r
  obsValSym (ObsArray r)     = ObsArray r
  obsValSym (ObsView r)      = ObsView r
  obsValSym (ObsHole r)      = ObsHole r
  obsValSym (ObsMemo r)      = ObsMemo r
  obsValSym (ObsClos xs)     = ObsClos (obsValsSym xs)
  obsValSym ObsTokNull       = ObsTokNull
  obsValSym (ObsTok r)       = ObsTok r

  export
  0 obsValsSym : {0 bij : AddrRel} -> {0 xs, ys : List Val} -> ObsVals bij xs ys -> ObsVals (symAddrRel bij) ys xs
  obsValsSym OVNil         = OVNil
  obsValsSym (OVCons x xs) = OVCons (obsValSym x) (obsValsSym xs)

0 obsFieldSym : {0 bij : AddrRel} -> {0 f1, f2 : Field} -> ObsField bij f1 f2 -> ObsField (symAddrRel bij) f2 f1
obsFieldSym (OFWhole v) = OFWhole (obsValSym v)
obsFieldSym (OFOpen r)  = OFOpen r

0 obsSlotSym : {0 bij : AddrRel} -> {0 e : Ty} -> {0 s1, s2 : ArraySlot e} -> ObsSlot bij s1 s2 -> ObsSlot (symAddrRel bij) s2 s1
obsSlotSym (OSVal v) = OSVal (obsValSym v)
obsSlotSym OSVac     = OSVac

0 obsContentsSym : {0 bij : AddrRel} -> {0 k : Kind} -> {0 c1, c2 : Contents k} -> ObsContents bij c1 c2 -> ObsContents (symAddrRel bij) c2 c1
obsContentsSym (OCCell fs)    = OCCell (all2Sym obsFieldSym fs)
obsContentsSym (OCSlots ss)   = OCSlots (all2Sym obsSlotSym ss)
obsContentsSym (OCDelayed cs) = OCDelayed (obsValsSym cs)
obsContentsSym OCForcing      = OCForcing
obsContentsSym (OCForced v)   = OCForced (obsValSym v)
obsContentsSym OCHoleN        = OCHoleN
obsContentsSym (OCHoleJ v)    = OCHoleJ (obsValSym v)

0 obsStateSym : {0 bij : AddrRel} -> {0 k : Kind} -> {0 s1, s2 : State k} -> ObsState bij s1 s2 -> ObsState (symAddrRel bij) s2 s1
obsStateSym (OStLive c)   = OStLive (obsContentsSym c)
obsStateSym (OStStatic c) = OStStatic (obsContentsSym c)
obsStateSym (OStToken fs) = OStToken (all2Sym obsFieldSym fs)
obsStateSym OStDead       = OStDead

0 obsEventSym : {0 bij : AddrRel} -> {0 e1, e2 : Event} -> ObsEvent bij e1 e2 -> ObsEvent (symAddrRel bij) e2 e1
obsEventSym (OEvStdout s)      = OEvStdout s
obsEventSym (OEvExit c)        = OEvExit c
obsEventSym (OEvCrash c l)     = OEvCrash c l
obsEventSym (OEvCrashMsg l m)  = OEvCrashMsg l m
obsEventSym (OEvCrashExit l n) = OEvCrashExit l n
obsEventSym (OEvOpaque as)     = OEvOpaque (obsValsSym as)

export
0 stateBijSym : {0 bij : AddrRel} -> {0 h1, h2 : Heap} -> StateBij bij h1 h2 -> StateBij (symAddrRel bij) h2 h1
stateBijSym sb =
  MkStateBij sb.inj sb.func
    (\r => let (s1 ** s2 ** (e1, e2, st)) = sb.objsOk r in (s2 ** s1 ** (e2, e1, obsStateSym st)))

export
0 heapEquivSym : {0 bij : AddrRel} -> {0 h1, h2 : Heap} -> HeapEquiv bij h1 h2 -> HeapEquiv (symAddrRel bij) h2 h1
heapEquivSym he =
  let sb = stateBijSym (heapEquivToStateBij he)
  in MkHeapEquiv sb.func sb.inj (all2Sym obsEventSym he.traceEq) (sym he.liveEq) (sym he.framesEq)
       sb.objsOk he.rightCov he.leftCov

export
0 obsValNotPlain : {0 bij : AddrRel} -> {0 v1, v2 : Val} ->
                   ObsVal bij v1 v2 -> isPlainVal v1 = True -> v1 = v2
obsValNotPlain (ObsScalar _ eq) _ = eq
obsValNotPlain (ObsArray _)     p = void (notPlainArr p)
obsValNotPlain (ObsPlain _)     p = absurd p
obsValNotPlain (ObsCell _)      p = absurd p
obsValNotPlain (ObsView _)      p = absurd p
obsValNotPlain (ObsHole _)      p = absurd p
obsValNotPlain (ObsMemo _)      p = absurd p
obsValNotPlain (ObsClos _)      p = absurd p
obsValNotPlain ObsTokNull       p = absurd p
obsValNotPlain (ObsTok _)       p = absurd p

mutual
  export
  0 obsValTrans : {0 r1, r2 : AddrRel} -> {0 v1, v2, v3 : Val} ->
                  ObsVal r1 v1 v2 -> ObsVal r2 v2 v3 -> ObsVal (compAddrRel r1 r2) v1 v3
  obsValTrans (ObsScalar p e1) q = ObsScalar p (trans e1 (obsValNotPlain q (rewrite sym e1 in p)))
  obsValTrans p (ObsScalar q e2) =
    let 0 eq12 = sym (obsValNotPlain (obsValSym p) q)
    in ObsScalar (rewrite eq12 in q) (trans eq12 e2)
  obsValTrans (ObsPlain xs) (ObsPlain ys) = ObsPlain (obsValsTrans xs ys)
  obsValTrans (ObsCell p) (ObsCell q)     = ObsCell (_ ** (p, q))
  obsValTrans (ObsArray p) (ObsArray q)   = ObsArray (_ ** (p, q))
  obsValTrans (ObsView p) (ObsView q)     = ObsView (_ ** (p, q))
  obsValTrans (ObsHole p) (ObsHole q)     = ObsHole (_ ** (p, q))
  obsValTrans (ObsMemo p) (ObsMemo q)     = ObsMemo (_ ** (p, q))
  obsValTrans (ObsClos xs) (ObsClos ys)   = ObsClos (obsValsTrans xs ys)
  obsValTrans ObsTokNull ObsTokNull       = ObsTokNull
  obsValTrans (ObsTok p) (ObsTok q)       = ObsTok (_ ** (p, q))

  export
  0 obsValsTrans : {0 r1, r2 : AddrRel} -> {0 xs, ys, zs : List Val} ->
                   ObsVals r1 xs ys -> ObsVals r2 ys zs -> ObsVals (compAddrRel r1 r2) xs zs
  obsValsTrans OVNil OVNil = OVNil
  obsValsTrans (OVCons x xs) (OVCons y ys) = OVCons (obsValTrans x y) (obsValsTrans xs ys)

0 obsFieldTrans : {0 r1, r2 : AddrRel} -> {0 f1, f2, f3 : Field} ->
                  ObsField r1 f1 f2 -> ObsField r2 f2 f3 -> ObsField (compAddrRel r1 r2) f1 f3
obsFieldTrans (OFWhole p) (OFWhole q) = OFWhole (obsValTrans p q)
obsFieldTrans (OFOpen p) (OFOpen q)   = OFOpen (_ ** (p, q))

0 obsSlotTrans : {0 r1, r2 : AddrRel} -> {0 e : Ty} -> {0 s1, s2, s3 : ArraySlot e} ->
                 ObsSlot r1 s1 s2 -> ObsSlot r2 s2 s3 -> ObsSlot (compAddrRel r1 r2) s1 s3
obsSlotTrans (OSVal p) (OSVal q) = OSVal (obsValTrans p q)
obsSlotTrans OSVac OSVac         = OSVac

0 obsContentsTrans : {0 r1, r2 : AddrRel} -> {0 k : Kind} -> {0 c1, c2, c3 : Contents k} ->
                     ObsContents r1 c1 c2 -> ObsContents r2 c2 c3 -> ObsContents (compAddrRel r1 r2) c1 c3
obsContentsTrans (OCCell xs) (OCCell ys)       = OCCell (all2Trans obsFieldTrans xs ys)
obsContentsTrans (OCSlots xs) (OCSlots ys)     = OCSlots (all2Trans obsSlotTrans xs ys)
obsContentsTrans (OCDelayed xs) (OCDelayed ys) = OCDelayed (obsValsTrans xs ys)
obsContentsTrans OCForcing OCForcing           = OCForcing
obsContentsTrans (OCForced p) (OCForced q)     = OCForced (obsValTrans p q)
obsContentsTrans OCHoleN OCHoleN               = OCHoleN
obsContentsTrans (OCHoleJ p) (OCHoleJ q)       = OCHoleJ (obsValTrans p q)

0 obsStateTrans : {0 r1, r2 : AddrRel} -> {0 k : Kind} -> {0 s1, s2, s3 : State k} ->
                  ObsState r1 s1 s2 -> ObsState r2 s2 s3 -> ObsState (compAddrRel r1 r2) s1 s3
obsStateTrans (OStLive p) (OStLive q)     = OStLive (obsContentsTrans p q)
obsStateTrans (OStStatic p) (OStStatic q) = OStStatic (obsContentsTrans p q)
obsStateTrans (OStToken xs) (OStToken ys) = OStToken (all2Trans obsFieldTrans xs ys)
obsStateTrans OStDead OStDead             = OStDead

0 obsEventTrans : {0 r1, r2 : AddrRel} -> {0 e1, e2, e3 : Event} ->
                 ObsEvent r1 e1 e2 -> ObsEvent r2 e2 e3 -> ObsEvent (compAddrRel r1 r2) e1 e3
obsEventTrans (OEvStdout s) (OEvStdout _)          = OEvStdout s
obsEventTrans (OEvExit c) (OEvExit _)              = OEvExit c
obsEventTrans (OEvCrash c l) (OEvCrash _ _)        = OEvCrash c l
obsEventTrans (OEvCrashMsg l m) (OEvCrashMsg _ _)  = OEvCrashMsg l m
obsEventTrans (OEvCrashExit l n) (OEvCrashExit _ _) = OEvCrashExit l n
obsEventTrans (OEvOpaque a1) (OEvOpaque a2)        = OEvOpaque (obsValsTrans a1 a2)

export
0 stateBijTrans : {0 r1, r2 : AddrRel} -> {0 h1, h2, h3 : Heap} ->
                  StateBij r1 h1 h2 -> StateBij r2 h2 h3 -> StateBij (compAddrRel r1 r2) h1 h3
stateBijTrans sb1 sb2 =
  MkStateBij
    (\{k}, {a}, {b}, {c}, (b1 ** (p1, q1)), (b2 ** (p2, q2)) =>
      sb2.func (replace {p = \x => r2.rel x b} (sb1.func p1 p2) q1) q2)
    (\{k}, {a}, {b}, {c}, (b1 ** (p1, q1)), (b2 ** (p2, q2)) =>
      sb1.inj (replace {p = \x => r1.rel a x} (sb2.inj q1 q2) p1) p2)
    (\(b ** (p, q)) =>
      let (s1 ** s2 ** (e1, e2, st1)) = sb1.objsOk p
          (s2' ** s3 ** (e2', e3, st2)) = sb2.objsOk q
      in case trans (sym e2) e2' of
           Refl => (s1 ** s3 ** (e1, e3, obsStateTrans st1 st2)))

export
0 heapEquivTrans : {0 r1, r2 : AddrRel} -> {0 h1, h2, h3 : Heap} ->
                   HeapEquiv r1 h1 h2 -> HeapEquiv r2 h2 h3 -> HeapEquiv (compAddrRel r1 r2) h1 h3
heapEquivTrans he1 he2 =
  let sb = stateBijTrans (heapEquivToStateBij he1) (heapEquivToStateBij he2)
  in MkHeapEquiv sb.func sb.inj
       (all2Trans obsEventTrans he1.traceEq he2.traceEq)
       (trans he1.liveEq he2.liveEq)
       (trans he1.framesEq he2.framesEq)
       sb.objsOk
       (\e1, hd1 =>
         let (b ** p) = he1.leftCov e1 hd1
             (s1 ** s2 ** (e1', e2, st1)) = he1.objsOk p
             (c ** q) = he2.leftCov e2 (trans (sym (obsStateHeld st1)) (rewrite sym (rightEq (trans (sym e1) e1')) in hd1))
         in (c ** (b ** (p, q))))
       (\e3, hd3 =>
         let (b ** q) = he2.rightCov e3 hd3
             (s2 ** s3 ** (e2, e3', st2)) = he2.objsOk q
             (a ** p) = he1.rightCov e2 (trans (obsStateHeld st2) (rewrite sym (rightEq (trans (sym e3) e3')) in hd3))
         in (a ** (b ** (p, q))))

-- Unified relational trace prefix

public export
0 ObsTracePrefix : Heap -> Heap -> Type
ObsTracePrefix h1 h2 =
  (bij : AddrRel ** pref : List Event ** rest : List Event **
    (StateBij bij h1 h2, All2 (ObsEvent bij) (heapTrace h1) pref, pref ++ rest = heapTrace h2))

public export
0 obsTracePrefixRefl : (h : Heap) -> (0 cl : heapAddrsClosed h = True) -> (0 clT : heapTraceClosed h = True) ->
                       ObsTracePrefix h h
obsTracePrefixRefl h cl clT =
  (presentAddrRel h ** heapTrace h ** [] ** (stateBijRefl h cl, obsTraceReflPresent h clT, appendNilRightNeutral (heapTrace h)))

public export
0 obsTracePrefixTrans : {0 h1, h2, h3 : Heap} -> ObsTracePrefix h1 h2 -> ObsTracePrefix h2 h3 -> ObsTracePrefix h1 h3
obsTracePrefixTrans (r1 ** p1 ** r1Rest ** (sb1, ev1, eq1)) (r2 ** p2 ** r2Rest ** (sb2, ev2, eq2)) =
  let (pref ** midRest ** (evA, _, splitEq)) =
        all2SplitAppend {xs = p1} {ys = r1Rest} (replace {p = \xs => All2 (ObsEvent r2) xs p2} (sym eq1) ev2)
  in (compAddrRel r1 r2 ** pref ** midRest ++ r2Rest **
       (stateBijTrans sb1 sb2, all2Trans obsEventTrans ev1 evA,
        trans (appendAssociative pref midRest r2Rest) (trans (cong (++ r2Rest) splitEq) eq2)))

-- Relational congruence law for authorized host/device oracles

public export
0 ExtendsBij : (0 bij, bij' : AddrRel) -> (0 h1, h2 : Heap) -> Type
ExtendsBij bij bij' h1 h2 =
  {0 k : Kind} -> {0 a, b : Addr k} -> bij.rel a b ->
  addrPresent a h1 = True -> addrPresent b h2 = True -> bij'.rel a b

public export
0 OracleRel : (0 bij : AddrRel) -> (retTy : Ty) ->
              Either EvalStop (Value retTy, Heap) -> Either EvalStop (Value retTy, Heap) -> Type
OracleRel bij retTy (Right (v1, h1')) (Right (v2, h2')) =
  (bij' : AddrRel ** (ExtendsBij bij bij' h1' h2', HeapEquiv bij' h1' h2', ObsVal bij' (retTy ** v1) (retTy ** v2)))
OracleRel bij _ (Left (StopExited c1 h1')) (Left (StopExited c2 h2')) =
  (bij' : AddrRel ** (ExtendsBij bij bij' h1' h2', StateBij bij' h1' h2', All2 (ObsEvent bij') (heapTrace h1') (heapTrace h2'), c1 = c2))
OracleRel bij _ (Left (StopCrashed k1 l1 h1')) (Left (StopCrashed k2 l2 h2')) =
  (bij' : AddrRel ** (ExtendsBij bij bij' h1' h2', StateBij bij' h1' h2', All2 (ObsEvent bij') (heapTrace h1') (heapTrace h2'), k1 = k2, l1 = l2))
OracleRel _ _ _ _ = Void

public export
0 obsValTyEq : {0 bij : AddrRel} -> {0 v1, v2 : Val} -> ObsVal bij v1 v2 -> fst v1 = fst v2
obsValTyEq (ObsScalar _ eq) = cong DPair.fst eq
obsValTyEq (ObsPlain _)     = Refl
obsValTyEq (ObsCell _)      = Refl
obsValTyEq (ObsArray _)     = Refl
obsValTyEq (ObsView _)      = Refl
obsValTyEq (ObsHole _)      = Refl
obsValTyEq (ObsMemo _)      = Refl
obsValTyEq (ObsClos _)      = Refl
obsValTyEq ObsTokNull       = Refl
obsValTyEq (ObsTok _)       = Refl

public export
0 ValidOracle : (0 imports : RustRegistry) -> HostOracle -> Type
ValidOracle imports oracle =
  ( (op : OpaqueOp) -> (args : List Val) -> (retTy : Ty) -> (h : Heap) ->
    (0 checked : CheckedOpaque imports op (map DPair.fst args) retTy) ->
    (0 clH : heapAddrsClosed h = True) -> (0 clT : heapTraceClosed h = True) -> (0 clA : allAddrsLiveList h args = True) ->
    ValidOracleRes op retTy h (oracle op args retTy h)
  , (op : OpaqueOp) -> (retTy : Ty) -> (bij : AddrRel) -> (args1, args2 : List Val) -> (h1, h2 : Heap) ->
    (0 checked : CheckedOpaque imports op (map DPair.fst args1) retTy) ->
    (0 he : HeapEquiv bij h1 h2) -> (0 av : ObsVals bij args1 args2) ->
    (0 cl1 : (heapAddrsClosed h1 = True, heapTraceClosed h1 = True, allAddrsLiveList h1 args1 = True)) ->
    (0 cl2 : (heapAddrsClosed h2 = True, heapTraceClosed h2 = True, allAddrsLiveList h2 args2 = True)) ->
    OracleRel bij retTy (oracle op args1 retTy h1) (oracle op args2 retTy h2) )

-- Outcome matching and run simulation

public export
data Finished : EvalOutcome -> Type where
  FinRet   : Finished (OutReturned v h)
  FinExit  : Finished (OutExited c h)
  FinCrash : Finished (OutCrashed k l h)

public export 0 MatchObs : (o1, o2 : EvalOutcome) -> Finished o1 -> Finished o2 -> Type
MatchObs (OutReturned v1 h1) (OutReturned v2 h2) FinRet FinRet =
  (bij : AddrRel ** (HeapEquiv bij h1 h2, ObsVal bij v1 v2, allAddrsLive h1 v1 = True, allAddrsLive h2 v2 = True))
MatchObs (OutExited c1 h1) (OutExited c2 h2) FinExit FinExit =
  (bij : AddrRel ** (StateBij bij h1 h2, All2 (ObsEvent bij) (heapTrace h1) (heapTrace h2), c1 = c2))
MatchObs (OutCrashed k1 l1 h1) (OutCrashed k2 l2 h2) FinCrash FinCrash =
  (bij : AddrRel ** (StateBij bij h1 h2, All2 (ObsEvent bij) (heapTrace h1) (heapTrace h2), k1 = k2, l1 = l2))
MatchObs _ _ _ _ = Void

export
0 matchObsRefl : {0 o : EvalOutcome} -> (f : Finished o) -> (0 cl : OutcomeClosed o) -> MatchObs o o f f
matchObsRefl {o = OutReturned v h} FinRet (hcl, tcl, vcl) =
  (presentAddrRel h ** (heapEquivRefl h hcl tcl, obsValRefl False v vcl, vcl, vcl))
matchObsRefl {o = OutExited _ h} FinExit (hcl, tcl) =
  (presentAddrRel h ** (stateBijRefl h hcl, obsTraceReflPresent h tcl, Refl))
matchObsRefl {o = OutCrashed _ _ h} FinCrash (hcl, tcl) =
  (presentAddrRel h ** (stateBijRefl h hcl, obsTraceReflPresent h tcl, Refl, Refl))

export
0 matchObsSym : {0 o1, o2 : EvalOutcome} -> {0 f1 : Finished o1} -> {0 f2 : Finished o2} ->
                MatchObs o1 o2 f1 f2 -> MatchObs o2 o1 f2 f1
matchObsSym {f1 = FinRet} {f2 = FinRet} (bij ** (he, ov, l1, l2)) =
  (symAddrRel bij ** (heapEquivSym he, obsValSym ov, l2, l1))
matchObsSym {f1 = FinExit} {f2 = FinExit} (bij ** (sb, ev, cEq)) =
  (symAddrRel bij ** (stateBijSym sb, all2Sym obsEventSym ev, sym cEq))
matchObsSym {f1 = FinCrash} {f2 = FinCrash} (bij ** (sb, ev, kEq, lEq)) =
  (symAddrRel bij ** (stateBijSym sb, all2Sym obsEventSym ev, sym kEq, sym lEq))

export
0 matchObsTrans : {0 o1, o2, o3 : EvalOutcome} ->
                  {0 f1 : Finished o1} -> {0 f2 : Finished o2} -> {0 f3 : Finished o3} ->
                  MatchObs o1 o2 f1 f2 -> MatchObs o2 o3 f2 f3 -> MatchObs o1 o3 f1 f3
matchObsTrans {f1 = FinRet}   {f2 = FinRet}   {f3 = FinRet}   (r1 ** (he1, ov1, l1, _)) (r2 ** (he2, ov2, _, l3)) =
  (compAddrRel r1 r2 ** (heapEquivTrans he1 he2, obsValTrans ov1 ov2, l1, l3))
matchObsTrans {f1 = FinExit}  {f2 = FinExit}  {f3 = FinExit}  (r1 ** (sb1, ev1, c1)) (r2 ** (sb2, ev2, c2)) =
  (compAddrRel r1 r2 ** (stateBijTrans sb1 sb2, all2Trans obsEventTrans ev1 ev2, trans c1 c2))
matchObsTrans {f1 = FinCrash} {f2 = FinCrash} {f3 = FinCrash} (r1 ** (sb1, ev1, k1, l1)) (r2 ** (sb2, ev2, k2, l2)) =
  (compAddrRel r1 r2 ** (stateBijTrans sb1 sb2, all2Trans obsEventTrans ev1 ev2, trans k1 k2, trans l1 l2))
matchObsTrans {f1 = FinRet}   {f2 = FinExit}  x _ = absurd x
matchObsTrans {f1 = FinRet}   {f2 = FinCrash} x _ = absurd x
matchObsTrans {f1 = FinExit}  {f2 = FinRet}   x _ = absurd x
matchObsTrans {f1 = FinExit}  {f2 = FinCrash} x _ = absurd x
matchObsTrans {f1 = FinCrash} {f2 = FinRet}   x _ = absurd x
matchObsTrans {f1 = FinCrash} {f2 = FinExit}  x _ = absurd x
matchObsTrans {f1 = FinRet}   {f2 = FinRet}   {f3 = FinExit}  _ y = absurd y
matchObsTrans {f1 = FinRet}   {f2 = FinRet}   {f3 = FinCrash} _ y = absurd y
matchObsTrans {f1 = FinExit}  {f2 = FinExit}  {f3 = FinRet}   _ y = absurd y
matchObsTrans {f1 = FinExit}  {f2 = FinExit}  {f3 = FinCrash} _ y = absurd y
matchObsTrans {f1 = FinCrash} {f2 = FinCrash} {f3 = FinRet}   _ y = absurd y
matchObsTrans {f1 = FinCrash} {f2 = FinCrash} {f3 = FinExit}  _ y = absurd y

public export 0 NoMachineFault : EvalOutcome -> Type
NoMachineFault (OutFault FaultOutOfFuel _) = ()
NoMachineFault (OutFault _ _)              = Void
NoMachineFault _                           = ()

public export 0 RunsEquiv : {0 fuel : Type} -> (f1, f2 : fuel -> EvalOutcome) -> Type
RunsEquiv f1 f2 =
  ( (k : fuel) -> (NoMachineFault (f1 k), NoMachineFault (f2 k))
  , (k1 : fuel) -> (fin1 : Finished (f1 k1)) -> (k2 : fuel ** fin2 : Finished (f2 k2) ** MatchObs (f1 k1) (f2 k2) fin1 fin2)
  , (k2 : fuel) -> (fin2 : Finished (f2 k2)) -> (k1 : fuel ** fin1 : Finished (f1 k1) ** MatchObs (f1 k1) (f2 k2) fin1 fin2)
  , (k1 : fuel) -> (k2 : fuel ** ObsTracePrefix (OutcomeHeap (f1 k1)) (OutcomeHeap (f2 k2)))
  , (k2 : fuel) -> (k1 : fuel ** ObsTracePrefix (OutcomeHeap (f2 k2)) (OutcomeHeap (f1 k1))) )

0 outcomeClosedHeaps : {0 o : EvalOutcome} -> OutcomeClosed o -> (heapAddrsClosed (OutcomeHeap o) = True, heapTraceClosed (OutcomeHeap o) = True)
outcomeClosedHeaps {o = OutReturned _ _} (h, t, _) = (h, t)
outcomeClosedHeaps {o = OutExited _ _}   (h, t)    = (h, t)
outcomeClosedHeaps {o = OutCrashed _ _ _} (h, t)   = (h, t)
outcomeClosedHeaps {o = OutFault _ _}    (h, t)    = (h, t)

0 noFinAtFuel : {0 o : EvalOutcome} -> {0 h : Heap} -> o = OutFault FaultOutOfFuel h -> Finished o -> Void
noFinAtFuel Refl f = case f of {}

export
0 runsRefl : {0 r : Nat -> EvalOutcome} ->
             ((k : Nat) -> (NoMachineFault (r k), OutcomeClosed (r k))) -> RunsEquiv r r
runsRefl ok =
  ( \k => (fst (ok k), fst (ok k))
  , \k, f => (k ** f ** matchObsRefl f (snd (ok k)))
  , \k, f => (k ** f ** matchObsRefl f (snd (ok k)))
  , \k => let (hc, tc) = outcomeClosedHeaps (snd (ok k)) in (k ** obsTracePrefixRefl (OutcomeHeap (r k)) hc tc)
  , \k => let (hc, tc) = outcomeClosedHeaps (snd (ok k)) in (k ** obsTracePrefixRefl (OutcomeHeap (r k)) hc tc) )

export
0 runsSym : {0 r1, r2 : Nat -> EvalOutcome} -> RunsEquiv r1 r2 -> RunsEquiv r2 r1
runsSym (nf, f, b, tf, tb) =
  ( \k => let (x, y) = nf k in (y, x)
  , \k2, f2 => let (k1 ** f1 ** m) = b k2 f2 in (k1 ** f1 ** matchObsSym m)
  , \k1, f1 => let (k2 ** f2 ** m) = f k1 f1 in (k2 ** f2 ** matchObsSym m)
  , tb, tf )

export
0 runsTrans : {0 r1, r2, r3 : Nat -> EvalOutcome} -> RunsEquiv r1 r2 -> RunsEquiv r2 r3 -> RunsEquiv r1 r3
runsTrans (nf1, f1, b1, tf1, tb1) (nf2, f2, b2, tf2, tb2) =
  ( \k => (fst (nf1 k), snd (nf2 k))
  , \k1, x1 => let (k2 ** x2 ** m1) = f1 k1 x1; (k3 ** x3 ** m2) = f2 k2 x2 in (k3 ** x3 ** matchObsTrans m1 m2)
  , \k3, x3 => let (k2 ** x2 ** m2) = b2 k3 x3; (k1 ** x1 ** m1) = b1 k2 x2 in (k1 ** x1 ** matchObsTrans m1 m2)
  , \k1 => let (k2 ** p1) = tf1 k1; (k3 ** p2) = tf2 k2 in (k3 ** obsTracePrefixTrans p1 p2)
  , \k3 => let (k2 ** p2) = tb2 k3; (k1 ** p1) = tb1 k2 in (k1 ** obsTracePrefixTrans p2 p1) )

export
0 runsSameSteps : {0 r1, r2 : Nat -> EvalOutcome} ->
                  ((k : Nat) -> (NoMachineFault (r1 k), OutcomeClosed (r1 k))) ->
                  ((k : Nat) -> r1 k = r2 k) -> RunsEquiv r1 r2
runsSameSteps ok eq =
  ( \k => (fst (ok k), rewrite sym (eq k) in fst (ok k))
  , \k, f1 => let (f2 ** m) = fst (step (eq k) (snd (ok k))) f1 in (k ** f2 ** m)
  , \k, f2 => let (f1 ** m) = snd (step (eq k) (snd (ok k))) f2 in (k ** f1 ** m)
  , \k => let (hc, tc) = outcomeClosedHeaps (snd (ok k)) in (k ** rewrite sym (eq k) in obsTracePrefixRefl (OutcomeHeap (r1 k)) hc tc)
  , \k => let (hc, tc) = outcomeClosedHeaps (snd (ok k)) in (k ** rewrite sym (eq k) in obsTracePrefixRefl (OutcomeHeap (r1 k)) hc tc) )
  where
    0 step : {0 a, b : EvalOutcome} -> (0 e : a = b) -> (0 cl : OutcomeClosed a) ->
             ((f1 : Finished a) -> (f2 : Finished b ** MatchObs a b f1 f2),
              (f2 : Finished b) -> (f1 : Finished a ** MatchObs a b f1 f2))
    step Refl cl = (\f => (f ** matchObsRefl f cl), \f => (f ** matchObsRefl f cl))

export
0 runsDelay : {0 r0, r1, r2 : Nat -> EvalOutcome} ->
              RunsEquiv r0 r1 ->
              (h : Heap ** (r2 Z = OutFault FaultOutOfFuel h, ObsTracePrefix h (OutcomeHeap (r1 Z)))) ->
              ((k : Nat) -> r2 (S k) = r1 k) -> RunsEquiv r0 r2
runsDelay (nf, fwd, bwd, tf, tb) (h ** (eqZ, prefZ)) shift =
  ( \k => (fst (nf k), case k of Z => rewrite eqZ in (); S j => rewrite shift j in snd (nf j))
  , \k0, f0 => let (k1 ** f1 ** m) = fwd k0 f0 in (S k1 ** rewrite shift k1 in f1 ** rewrite shift k1 in m)
  , \k2, f2 => case k2 of
      Z => absurd (noFinAtFuel eqZ f2)
      S j => let (k0 ** f0 ** m) = bwd j (rewrite sym (shift j) in f2) in (k0 ** f0 ** rewrite shift j in m)
  , \k0 => let (k1 ** p) = tf k0 in (S k1 ** rewrite shift k1 in p)
  , \k2 => case k2 of
      Z => let (k0 ** p) = tb Z in (k0 ** rewrite eqZ in obsTracePrefixTrans prefZ p)
      S j => let (k0 ** p) = tb j in (k0 ** rewrite shift j in p) )

-- Endpoint-indexed module & function observation contracts (actual `imports`)

public export
0 FnModLaw : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
             (0 m1 : LinkedMod ph1 imports plain) -> (0 m2 : LinkedMod ph2 imports plain) ->
             (0 f1, f2 : FnGraph) -> Type
FnModLaw m1 m2 f1 f2 =
  (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
  (args : List Val) -> (h : Heap) -> (0 entry : LegalEntry m1.mod plain f1 args h) ->
  RunsEquiv (\k => runFnWith oracle k m1.mod.fns f1 args h) (\k => runFnWith oracle k m2.mod.fns f2 args h)

public export
0 ModFnPairObs : (0 imports : RustRegistry) -> (0 plain : List Nat) -> (0 m1, m2 : UIRModule) -> Maybe FnGraph -> Maybe FnGraph -> Type
ModFnPairObs imports plain m1 m2 (Just f1) (Just f2) =
  (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
  (args : List Val) -> (h : Heap) -> (0 entry : RootEntryOk plain m1 f1 args h) ->
  RunsEquiv (\k => runFnWith oracle k m1.fns f1 args h) (\k => runFnWith oracle k m2.fns f2 args h)
ModFnPairObs _ _ _ _ _ _ = Void

public export
0 ModFnPairSim : (0 imports : RustRegistry) -> (0 plain : List Nat) -> (0 m1, m2 : UIRModule) -> Maybe FnGraph -> Maybe FnGraph -> Type
ModFnPairSim imports plain m1 m2 (Just f1) (Just f2) =
  (RootParamSpecs f2 = RootParamSpecs f1, f2.retTy = f1.retTy, ModFnPairObs imports plain m1 m2 (Just f1) (Just f2))
ModFnPairSim _ _ _ _ _ _ = Void

export
0 fnModLawToRootObs : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
                      {0 m1 : LinkedMod ph1 imports plain} -> {0 m2 : LinkedMod ph2 imports plain} ->
                      {0 f1, f2 : FnGraph} ->
                      Elem f1 m1.mod.fns -> FnModLaw m1 m2 f1 f2 ->
                      ModFnPairObs imports plain m1.mod m2.mod (Just f1) (Just f2)
fnModLawToRootObs el law oracle okO args h entry =
  law oracle okO args h (rootEntryToLegal el entry)

export
0 fnModLawToPairSim : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
                      {0 m1 : LinkedMod ph1 imports plain} -> {0 m2 : LinkedMod ph2 imports plain} ->
                      {0 f1, f2 : FnGraph} ->
                      (0 specsEq : RootParamSpecs f2 = RootParamSpecs f1) ->
                      (0 retEq : f2.retTy = f1.retTy) ->
                      Elem f1 m1.mod.fns -> FnModLaw m1 m2 f1 f2 ->
                      ModFnPairSim imports plain m1.mod m2.mod (Just f1) (Just f2)
fnModLawToPairSim specsEq retEq el law = (specsEq, retEq, fnModLawToRootObs el law)

public export
0 LinkedModuleObs : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
                    (0 before : LinkedMod ph1 imports plain) ->
                    (0 after  : LinkedMod ph2 imports plain) -> Type
LinkedModuleObs before after =
  (rid : FnId) -> (0 isRoot : Elem rid (forget before.mod.roots)) ->
  ModFnPairObs imports plain before.mod after.mod
    (find (\f => f.fnId == rid) before.mod.fns)
    (find (\f => f.fnId == rid) after.mod.fns)

public export
record ModuleSim {0 ph1, ph2 : Phase} {0 imports : RustRegistry} {0 plain : List Nat}
                 (0 before : LinkedMod ph1 imports plain)
                 (0 after  : LinkedMod ph2 imports plain) where
  constructor MkModuleSim
  0 sameRoots : after.mod.roots = before.mod.roots
  0 sameSums  : after.mod.sums  = before.mod.sums
  0 rootsOk   : (rid : FnId) -> (0 isRoot : Elem rid (forget before.mod.roots)) ->
                ModFnPairSim imports plain before.mod after.mod
                  (find (\f => f.fnId == rid) before.mod.fns)
                  (find (\f => f.fnId == rid) after.mod.fns)

0 liftPair : {0 imports : RustRegistry} -> {0 plain : List Nat} -> {0 m1, m2 : UIRModule} -> {0 r1, r2 : Maybe FnGraph} ->
             ModFnPairSim imports plain m1 m2 r1 r2 -> ModFnPairObs imports plain m1 m2 r1 r2
liftPair {r1 = Just _} {r2 = Just _} (_, _, obs) = obs
liftPair {r1 = Nothing} v = v
liftPair {r1 = Just _} {r2 = Nothing} v = v

export
0 liftModuleSim : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
                  {0 before : LinkedMod ph1 imports plain} -> {0 after : LinkedMod ph2 imports plain} ->
                  ModuleSim before after -> LinkedModuleObs before after
liftModuleSim (MkModuleSim _ _ rOk) rid isRoot = liftPair (rOk rid isRoot)

export
0 modSimRefl : {0 ph : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
               (0 m : LinkedMod ph imports plain) ->
               (0 hasRoots : (rid : FnId) -> Elem rid (forget m.mod.roots) -> (f : FnGraph ** find (\x => x.fnId == rid) m.mod.fns = Just f)) ->
               (0 nf : (rid : FnId) -> (0 isRoot : Elem rid (forget m.mod.roots)) ->
                       (f : FnGraph) -> find (\x => x.fnId == rid) m.mod.fns = Just f ->
                       (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
                       (args : List Val) -> (h : Heap) -> (0 entry : RootEntryOk plain m.mod f args h) ->
                       (k : Nat) -> (NoMachineFault (runFnWith oracle k m.mod.fns f args h), OutcomeClosed (runFnWith oracle k m.mod.fns f args h))) ->
               ModuleSim m m
modSimRefl m hasRoots nf =
  MkModuleSim Refl Refl $ \rid, isRoot =>
    let 0 (f ** hit) = hasRoots rid isRoot
    in rewrite hit in (Refl, Refl, \oracle, okO, args, h, entry => runsRefl (nf rid isRoot f hit oracle okO args h entry))

0 symPair : {0 imports : RustRegistry} -> {0 plain : List Nat} -> {0 m1, m2 : UIRModule} -> (0 sS : m2.sums = m1.sums) ->
            {0 r1, r2 : Maybe FnGraph} -> ModFnPairSim imports plain m1 m2 r1 r2 -> ModFnPairSim imports plain m2 m1 r2 r1
symPair sS {r1 = Just _} {r2 = Just _} (specsEq, retEq, obs) =
  (sym specsEq, sym retEq, \oracle, okO, args, h, (noF, valid2) =>
    runsSym (obs oracle okO args h (noF, transportValidEntry (sym sS) (sym specsEq) valid2)))
symPair _ {r1 = Nothing} v = absurd v
symPair _ {r1 = Just _} {r2 = Nothing} v = absurd v

export
0 modSimSym : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
              {0 m1 : LinkedMod ph1 imports plain} -> {0 m2 : LinkedMod ph2 imports plain} ->
              ModuleSim m1 m2 -> ModuleSim m2 m1
modSimSym (MkModuleSim sR sS rOk) =
  MkModuleSim (sym sR) (sym sS) $ \rid, isRoot2 =>
    symPair sS (rOk rid (rewrite sym sR in isRoot2))

0 transPair : {0 imports : RustRegistry} -> {0 plain : List Nat} -> {0 m1, m2, m3 : UIRModule} -> (0 sS1 : m2.sums = m1.sums) ->
              {0 r1, r2, r3 : Maybe FnGraph} ->
              ModFnPairSim imports plain m1 m2 r1 r2 -> ModFnPairSim imports plain m2 m3 r2 r3 -> ModFnPairSim imports plain m1 m3 r1 r3
transPair sS1 {r1 = Just _} {r2 = Just _} {r3 = Just _} (sp12, rt12, o12) (sp23, rt23, o23) =
  (trans sp23 sp12, trans rt23 rt12, \oracle, okO, args, h, entry1@(noF, valid1) =>
    runsTrans (o12 oracle okO args h entry1)
              (o23 oracle okO args h (noF, transportValidEntry sS1 sp12 valid1)))
transPair _ {r1 = Nothing} v _ = absurd v
transPair _ {r1 = Just _} {r2 = Nothing} v _ = absurd v
transPair _ {r1 = Just _} {r2 = Just _} {r3 = Nothing} _ v = absurd v

export
0 modSimTrans : {0 ph1, ph2, ph3 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
                {0 m1 : LinkedMod ph1 imports plain} -> {0 m2 : LinkedMod ph2 imports plain} -> {0 m3 : LinkedMod ph3 imports plain} ->
                ModuleSim m1 m2 -> ModuleSim m2 m3 -> ModuleSim m1 m3
modSimTrans (MkModuleSim sR1 sS1 rOk1) (MkModuleSim sR2 sS2 rOk2) =
  MkModuleSim (trans sR2 sR1) (trans sS2 sS1) $ \rid, isRoot1 =>
    transPair sS1 (rOk1 rid isRoot1) (rOk2 rid (rewrite sR1 in isRoot1))

-- Direct-result transfer and fold-synthesis operational laws (HQ 16:46 UTC)

0 eqNatSelf : (n : Nat) -> (n == n) = True
eqNatSelf Z = Refl
eqNatSelf (S k) = eqNatSelf k

0 equalNatSelf' : (n : Nat) -> equalNat n n = True
equalNatSelf' Z = Refl
equalNatSelf' (S k) = equalNatSelf' k

0 decEqTyRefl : (t : Ty) -> decEqTy t t = Yes Refl
decEqTyRefl t with (decEqTy t t)
  _ | No no = void (no Refl)
  _ | Yes Refl = Refl

0 setAssocNatRestore : {0 v : Type} -> (n : Nat) -> (old, new : v) -> (rows : List (Nat, v)) ->
                       lookup n rows = Just old ->
                       setAssoc n old (setAssoc n new rows) = rows
setAssocNatRestore _ _ _ [] eq = absurd eq
setAssocNatRestore n old new ((k, w) :: rest) eq with (n == k) proof p
  _ | True =
        let 0 eqNK : Equal n k
            eqNK = eqNatTrue n k p
        in rewrite eqNK in rewrite eqNatSelf k in rewrite justInj eq in Refl
  _ | False =
        rewrite p in cong ((k, w) ::) (setAssocNatRestore n old new rest eq)

0 setAssocNatHit : {0 v : Type} -> {0 old : v} -> (n : Nat) -> (val : v) -> (rows : List (Nat, v)) ->
                   lookup n rows = Just old ->
                   lookup n (setAssoc n val rows) = Just val
setAssocNatHit _ _ [] eq = absurd eq
setAssocNatHit n val ((k, w) :: rest) eq with (n == k) proof p
  _ | True = rewrite p in Refl
  _ | False = rewrite p in setAssocNatHit n val rest eq

0 headDropMapWhole : (idx : Nat) -> (vs : List Val) -> (x : Val) ->
                     head' (drop idx vs) = Just x ->
                     head' (drop idx (map Whole vs)) = Just (Whole x)
headDropMapWhole Z     []        _ eq = absurd eq
headDropMapWhole (S _) []        _ eq = absurd eq
headDropMapWhole Z     (_ :: _)  _ eq = cong (map Whole) eq
headDropMapWhole (S k) (_ :: vs) x eq = headDropMapWhole k vs x eq

0 traverseWhole : (f : Field -> Maybe Val) ->
                  (0 onWhole : (v : Val) -> f (Whole v) = Just v) ->
                  (vs : List Val) ->
                  traverse f (map Whole vs) = Just vs
traverseWhole _ _ [] = Refl
traverseWhole f onWhole (v :: vs) =
  rewrite onWhole v in rewrite traverseWhole f onWhole vs in Refl

0 plainMapWhole : (tag : CtorTag) -> (vs, ps : List Val) -> (h : Heap) ->
                  UOp.Eval.plain tag (map Whole vs) h = Just ps -> ps = vs
plainMapWhole _ [] _ _ eq = sym (justInj eq)
plainMapWhole tag (v :: vs) _ h eq with (elem tag.sumId h.uncounted)
  _ | False = absurd eq
  _ | True = justInj (trans (sym eq) (traverseWhole _ (\_ => Refl) (v :: vs)))

0 rowAtLookupWitness : {0 k : Kind} -> {0 a : Addr k} -> {0 s : State k} ->
                       (rows : List (Nat, (j : Kind ** State j))) ->
                       rowAt a rows = Right s ->
                       lookup a.number rows = Just (k ** s)
rowAtLookupWitness rows eq with (lookup a.number rows)
  _ | Nothing = absurd eq
  _ | Just (kind ** st) =
        case headRowEq (sameKind kind k) eq of
          (Refl ** sEq) => cong (\x => Just (k ** x)) sEq

0 sameKindRefl : (k : Kind) -> sameKind k k = Just Refl
sameKindRefl Cells      = Refl
sameKindRefl (Arrays t) = rewrite decEqTyRefl t in Refl
sameKindRefl (Memos t)  = rewrite decEqTyRefl t in Refl
sameKindRefl Holes      = Refl

0 rowAtPutHit : {0 k : Kind} -> (a : Addr k) -> (old, new : State k) ->
                (rows : List (Nat, (j : Kind ** State j))) ->
                lookup a.number rows = Just (k ** old) ->
                rowAt a (setAssoc a.number (k ** new) rows) = Right new
rowAtPutHit {k} a old new rows lk =
  let 0 lk' = setAssocNatHit a.number (k ** new) rows lk
      0 sk  = sameKindRefl k
  in trans (cong (lookupToRow a) lk') (rewrite sk in Refl)

export
0 heapEquivIgnoreCounters : {0 bij : AddrRel} -> {0 h1, h2 : Heap} -> {0 a', r' : Nat} ->
                            HeapEquiv bij h1 h2 ->
                            HeapEquiv bij h1 ({ allocsMade := a', rcOpsCount := r' } h2)
heapEquivIgnoreCounters {h2 = MkHeap _ _ _ _ _ _ _ _} (MkHeapEquiv fn inj tr lv fr ob lc rc) =
  MkHeapEquiv fn inj tr lv fr ob lc rc

export
0 dupDropCellCancel : {0 sid : Nat} -> (a : Addr Cells) -> (h : Heap) ->
                      {0 extra : Nat} -> {0 c : Contents Cells} ->
                      (0 st : stateAt a h = Right (Live extra c)) ->
                      (0 cl : heapAddrsClosed h = True) ->
                      (0 clT : heapTraceClosed h = True) ->
                      ( (dupVal (TSum sid ** VCell a) h >>= dropVal VDFull (TSum sid ** VCell a))
                          = Right ({ rcOpsCount $= (S . S) } h)
                      , HeapEquiv (presentAddrRel h) h ({ rcOpsCount $= (S . S) } h) )
dupDropCellCancel {sid} a h@(MkHeap nx objs cafs frs tr am rc unc) {extra} {c} st cl clT =
  let 0 lk : Equal (lookup a.number objs) (Just (the (j : Kind ** State j) (Cells ** Live extra c)))
      lk = rowAtLookupWitness objs st
      0 putHit : Equal (rowAt a (setAssoc a.number (Cells ** Live (S extra) c) objs)) (Right {a = MachineFault} (Live (S extra) c))
      putHit = rowAtPutHit a (Live extra c) (Live (S extra) c) objs lk
      0 restore : Equal (setAssoc a.number (Cells ** Live extra c) (setAssoc a.number (Cells ** Live (S extra) c) objs)) objs
      restore = setAssocNatRestore a.number (Cells ** Live extra c) (Cells ** Live (S extra) c) objs lk
      0 stepEq : Equal (dupVal (TSum sid ** VCell a) h >>= dropVal VDFull (TSum sid ** VCell a))
                       (Right {a = MachineFault} (MkHeap nx objs cafs frs tr am (S (S rc)) unc))
      stepEq =
        rewrite st in
        rewrite putHit in
        rewrite restore in
        Refl
  in (stepEq, heapEquivIgnoreCounters (heapEquivRefl h cl clT))

0 conStepVal : (oracle : HostOracle) -> (prog : List FnGraph) -> (self : FnGraph) ->
               (conId : UOpId) -> (r : RegionId) -> (xs : List UOpId) ->
               (sid, cid : Nat) -> (vs : List Val) -> (h : Heap) ->
               nextWith oracle prog self (mkStmtNode conId (TSum sid) r xs (InstCon sid cid FreshCell)).node vs h
                 = Done (Right (construct FreshCell (MkCtorTag sid cid) (map Whole vs) h))
conStepVal _ _ _ _ _ _ sid cid vs h
  with (construct FreshCell (MkCtorTag sid cid) (map Whole vs) h)
  _ | (v, h2) with (decEqTy (TSum sid) (TSum sid))
    _ | No no = void (no Refl)
    _ | Yes Refl = Refl

0 inspectMaybe : (m : Maybe a) -> Either (m = Nothing) (x : a ** m = Just x)
inspectMaybe Nothing  = Left Refl
inspectMaybe (Just x) = Right (x ** Refl)

export
0 directConTagStep : (oracle : HostOracle) -> (prog : List FnGraph) -> (self : FnGraph) ->
                     (conId, tagId, callId : UOpId) -> (r, r2 : RegionId) -> (xs : List UOpId) ->
                     (sid, cid : Nat) -> (vs : List Val) -> (h : Heap) ->
                     ( nextWith oracle prog self (mkStmtNode conId (TSum sid) r xs (InstCon sid cid FreshCell)).node vs h
                         = Done (Right (construct FreshCell (MkCtorTag sid cid) (map Whole vs) h))
                     , nextWith oracle prog self (mkStmtNode tagId (TInt W32 Unsigned) r2 [callId] InstTag).node
                         [(TSum sid ** fst (construct FreshCell (MkCtorTag sid cid) (map Whole vs) h))]
                         (snd (construct FreshCell (MkCtorTag sid cid) (map Whole vs) h))
                         = Done (Right (word W32 Unsigned (cast cid), snd (construct FreshCell (MkCtorTag sid cid) (map Whole vs) h))) )
directConTagStep oracle prog self conId tagId callId r r2 xs sid cid vs (MkHeap nx objs cafs frs tr am rc unc) =
  ( conStepVal oracle prog self conId r xs sid cid vs (MkHeap nx objs cafs frs tr am rc unc)
  , case inspectMaybe (UOp.Eval.plain (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frs tr am rc unc)) of
      Left plEq => rewrite plEq in rewrite equalNatSelf' nx in Refl
      Right (_ ** plEq) => rewrite plEq in Refl )

export
0 directConFieldStep : (oracle : HostOracle) -> (prog : List FnGraph) -> (self : FnGraph) ->
                       (fldId, callId : UOpId) -> (r2 : RegionId) ->
                       (sid, cid, idx : Nat) -> (fieldTy : Ty) -> (fv : Value fieldTy) ->
                       (vs : List Val) -> (h : Heap) ->
                       (0 hit : head' (drop idx vs) = Just (fieldTy ** fv)) ->
                       nextWith oracle prog self
                         (mkStmtNode fldId fieldTy r2 [callId] (InstField sid cid idx) {result = Refl}).node
                         [(TSum sid ** fst (construct FreshCell (MkCtorTag sid cid) (map Whole vs) h))]
                         (snd (construct FreshCell (MkCtorTag sid cid) (map Whole vs) h))
                       = Done (Right (fv, snd (construct FreshCell (MkCtorTag sid cid) (map Whole vs) h)))
directConFieldStep _ _ _ _ _ _ sid cid idx fieldTy fv vs (MkHeap nx objs cafs frs tr am rc unc) hit =
  case inspectMaybe (UOp.Eval.plain (MkCtorTag sid cid) (map Whole vs) (MkHeap nx objs cafs frs tr am rc unc)) of
    Left plEq =>
      rewrite plEq in
      rewrite equalNatSelf' nx in
      rewrite headDropMapWhole idx vs (fieldTy ** fv) hit in
      rewrite decEqTyRefl fieldTy in
      Refl
    Right (ps ** plEq) =>
      rewrite plEq in
      rewrite plainMapWhole (MkCtorTag sid cid) vs ps (MkHeap nx objs cafs frs tr am rc unc) plEq in
      rewrite hit in
      rewrite decEqTyRefl fieldTy in
      Refl

export
0 directFreshCellDropEquiv : (sid, cid : Nat) -> (vs : List Val) -> (h : Heap) ->
                           (0 nonPlain : UOp.Eval.plain (MkCtorTag sid cid) (map Whole vs) h = Nothing) ->
                           (0 allPlain : all UOp.Eval.isPlainVal vs = True) ->
                           (0 cl : heapAddrsClosed h = True) ->
                           (0 clT : heapTraceClosed h = True) ->
                           (0 keys : distinctKeysBelow h.next h.objects = True) ->
                           let (vCell, hCell) = construct FreshCell (MkCtorTag sid cid) (map Whole vs) h
                               hAfter = { next $= S, objects $= ((h.next, (Cells ** Dead)) ::), allocsMade $= S, rcOpsCount $= S } h
                           in ( dropVal VDFull (TSum sid ** vCell) hCell = Right hAfter
                              , HeapEquiv (presentAddrRel h) h hAfter )
directFreshCellDropEquiv sid cid vs h@(MkHeap nx objs cafs frs tr am rc unc) nonPlain allPlain cl clT keys =
  let 0 allFieldsPlain : Equal (all UOp.Eval.isPlainVal (map Eval.fieldToVal (map Whole vs))) True
      allFieldsPlain = rewrite mapFieldWhole vs in allPlain
      0 dropEq : Equal (dropVal VDFull (TSum sid ** VCell (At nx))
                   (MkHeap (S nx) ((nx, (Cells ** Live 0 (Cell (MkCtorTag sid cid) (map Whole vs)))) :: objs) cafs frs tr (S am) rc unc))
                   (Right {a = MachineFault} (MkHeap (S nx) ((nx, (Cells ** Dead)) :: objs) cafs frs tr (S am) (S rc) unc))
      dropEq =
        rewrite equalNatSelf' nx in
        rewrite equalNatSelf' nx in
        rewrite allFieldsPlain in
        Refl
      0 he : HeapEquiv (presentAddrRel h) h (MkHeap (S nx) ((nx, (Cells ** Dead)) :: objs) cafs frs tr (S am) (S rc) unc)
      he = heapEquivIgnoreCounters (heapEquivFreshDead {k0 = Cells} h cl clT keys)
  in rewrite nonPlain in (dropEq, he)
  where
    0 mapFieldWhole : (xs : List Val) -> map Eval.fieldToVal (map Whole xs) = xs
    mapFieldWhole [] = Refl
    mapFieldWhole (x :: xs) = cong (x ::) (mapFieldWhole xs)

0 releasePlainIgnored : (bound : Nat) -> (v : Val) -> (h : Heap) ->
                        UOp.Eval.isPlainVal v = True ->
                        evalRelease bound VDFull v h = Right h
releasePlainIgnored bound v h ok with (owns v)
  releasePlainIgnored _ _ _ _  | Plain         = Refl
  releasePlainIgnored _ _ _ _  | Writer        = Refl
  releasePlainIgnored _ _ _ ok | Credit _      = absurd ok
  releasePlainIgnored _ _ _ ok | Inline        = absurd ok
  releasePlainIgnored _ _ _ ok | Captures      = absurd ok
  releasePlainIgnored _ _ _ ok | Destination _ = absurd ok
  releasePlainIgnored _ _ _ ok | Storage _     = absurd ok

export
0 directFreshCellOwnedChildDropEquiv :
  (sid, cid, csid : Nat) -> (scalarVal : Val) -> (child : Addr Cells) -> (h : Heap) ->
  {0 extra : Nat} -> {0 childC : Contents Cells} ->
  (0 scPlain : UOp.Eval.isPlainVal scalarVal = True) ->
  (0 nonPlain : UOp.Eval.plain (MkCtorTag sid cid) (map Whole [scalarVal, (TSum csid ** VCell child)]) h = Nothing) ->
  (0 stChild : stateAt child h = Right (Live extra childC)) ->
  (0 cl : heapAddrsClosed h = True) ->
  (0 clT : heapTraceClosed h = True) ->
  (0 keys : distinctKeysBelow h.next h.objects = True) ->
  let (vCell, hCell) = construct FreshCell (MkCtorTag sid cid) (map Whole [scalarVal, (TSum csid ** VCell child)]) h
      hAfter = { next $= S, objects $= ((h.next, (Cells ** Dead)) ::), allocsMade $= S, rcOpsCount $= (S . S . S) } h
  in ( (dupVal (TSum csid ** VCell child) hCell >>= dropVal VDFull (TSum sid ** vCell)) = Right hAfter
     , HeapEquiv (presentAddrRel h) h hAfter )
directFreshCellOwnedChildDropEquiv sid cid csid scalarVal child h@(MkHeap nx objs cafs frs tr am rc unc)
                                   {extra} {childC} scPlain nonPlain stChild cl clT keys =
  let 0 below = fst (splitAnd keys)
      0 childNeq : Equal (child.number == nx) False
      childNeq = ltNotEq child.number nx (elemKeyLt below (rowAtToElem objs stChild))
      0 lkChild : Equal (lookup child.number objs) (Just (the (j : Kind ** State j) (Cells ** Live extra childC)))
      lkChild = rowAtLookupWitness objs stChild
      0 putChildHit : Equal (rowAt child (setAssoc child.number (Cells ** Live (S extra) childC) objs)) (Right {a = MachineFault} (Live (S extra) childC))
      putChildHit = rowAtPutHit child (Live extra childC) (Live (S extra) childC) objs lkChild
      0 restoreChild : Equal (setAssoc child.number (Cells ** Live extra childC) (setAssoc child.number (Cells ** Live (S extra) childC) objs)) objs
      restoreChild = setAssocNatRestore child.number (Cells ** Live extra childC) (Cells ** Live (S extra) childC) objs lkChild
      0 hCell : Heap
      hCell = MkHeap (S nx) ((nx, (Cells ** Live 0 (Cell (MkCtorTag sid cid) [Whole scalarVal, Whole (TSum csid ** VCell child)]))) :: objs) cafs frs tr (S am) rc unc
      0 hDup : Heap
      hDup = MkHeap (S nx) ((nx, (Cells ** Live 0 (Cell (MkCtorTag sid cid) [Whole scalarVal, Whole (TSum csid ** VCell child)]))) :: setAssoc child.number (Cells ** Live (S extra) childC) objs) cafs frs tr (S am) (S rc) unc
      0 hDead : Heap
      hDead = MkHeap (S nx) ((nx, (Cells ** Dead)) :: setAssoc child.number (Cells ** Live (S extra) childC) objs) cafs frs tr (S am) (S (S rc)) unc
      0 hAfter : Heap
      hAfter = MkHeap (S nx) ((nx, (Cells ** Dead)) :: objs) cafs frs tr (S am) (S (S (S rc))) unc
      0 dupEq : Equal (dupVal (TSum csid ** VCell child) hCell) (Right {a = MachineFault} hDup)
      dupEq = rewrite childNeq in rewrite stChild in rewrite childNeq in Refl
      0 dropEq : Equal (dropVal VDFull (TSum sid ** VCell (At nx)) hDup) (Right {a = MachineFault} hAfter)
      dropEq =
        rewrite equalNatSelf' nx in
        rewrite equalNatSelf' nx in
        rewrite scPlain in
        rewrite releasePlainIgnored (owed hDead.objects) scalarVal hDead scPlain in
        rewrite childNeq in
        rewrite putChildHit in
        rewrite childNeq in
        rewrite restoreChild in
        Refl
      0 stepEq : Equal (dupVal (TSum csid ** VCell child) hCell >>= dropVal VDFull (TSum sid ** VCell (At nx)))
                       (Right {a = MachineFault} hAfter)
      stepEq = rewrite dupEq in dropEq
      0 he : HeapEquiv (presentAddrRel h) h hAfter
      he = heapEquivIgnoreCounters (heapEquivFreshDead {k0 = Cells} h cl clT keys)
  in rewrite nonPlain in (stepEq, he)

-- Strict sole-observer, tail-transfer edge, and operational step evidence (HQ 17:00 UTC)

public export
0 nodeAllocatesSum : Nat -> Instruction -> Bool
nodeAllocatesSum _   (InstCon _ _ StaticCell) = False
nodeAllocatesSum sid (InstCon s _ _)          = s == sid
nodeAllocatesSum sid (InstReuse s _ _)        = s == sid
nodeAllocatesSum _   _                        = False

public export
0 NotAllocatesSum : (0 sid : Nat) -> UOpNode -> Type
NotAllocatesSum sid nd = nodeAllocatesSum sid nd.instr = False

public export
0 NoFreshSumAlloc : (0 sid : Nat) -> FnGraph -> Type
NoFreshSumAlloc sid fg = All (NotAllocatesSum sid) fg.nodes

public export
0 NoOtherCallToNode : (0 target, ownerId : FnId) -> (0 siteId : UOpId) ->
                      FnGraph -> UOpNode -> Type
NoOtherCallToNode target ownerId siteId fg nd =
  case directCall nd of
    Nothing => ()
    Just ct => if ct.callee == target
                 then Either (fg.fnId = target, ct.kind = TailCall)
                             (fg.fnId = ownerId, nd.nodeId = siteId, ct.kind = DirectCall)
                 else ()

public export
record SoleObserver (0 mod : UIRModule) (0 callerId, workerId : FnId) (0 siteId : UOpId) where
  constructor MkSoleObserver
  0 distinctFns  : Not (callerId = workerId)
  0 nonRoot      : Not (Elem workerId (forget mod.roots))
  0 observedSite : (caller : FnGraph ** nd : UOpNode **
                    (find (\f => f.fnId == callerId) mod.fns = Just caller,
                     Elem nd caller.nodes,
                     nd.nodeId = siteId,
                     directCall nd = Just (MkCallTarget DirectCall workerId)))
  0 workerIn     : (worker : FnGraph ** find (\f => f.fnId == workerId) mod.fns = Just worker)
  0 uniqueSite   : All (\fg => All (NoOtherCallToNode workerId callerId siteId fg) fg.nodes) mod.fns

public export
0 OnlyTailCallToNode : (0 target : FnId) -> FnGraph -> UOpNode -> Type
OnlyTailCallToNode target fg nd =
  case directCall nd of
    Nothing => ()
    Just ct => if ct.callee == target then ct.kind = TailCall else ()

public export
record TailTransferEdge (0 mod : UIRModule) (0 callerId, workerId : FnId) (0 siteId : UOpId) where
  constructor MkTailTransferEdge
  0 nonRoot     : Not (Elem workerId (forget mod.roots))
  0 tailSite    : (caller : FnGraph ** nd : UOpNode **
                   (find (\f => f.fnId == callerId) mod.fns = Just caller,
                    Elem nd caller.nodes,
                    nd.nodeId = siteId,
                    directCall nd = Just (MkCallTarget TailCall workerId)))
  0 workerAlive : (worker : FnGraph ** find (\f => f.fnId == workerId) mod.fns = Just worker)
  0 allTailIn   : All (\fg => All (OnlyTailCallToNode workerId fg) fg.nodes) mod.fns

export
0 directCallStep : (oracle : HostOracle) -> (prog : List FnGraph) -> (self, worker : FnGraph) ->
                   (siteId : UOpId) -> (retTy : Ty) -> (home : RegionId) -> (args : List UOpId) ->
                   (vs : List Val) -> (h : Heap) ->
                   (0 hit : find (\f => f.fnId == worker.fnId) prog = Just worker) ->
                   nextWith oracle prog self (mkStmtNode siteId retTy home args (InstCall worker.fnId) {result = Refl}).node vs h
                     = Apart worker worker.root vs h (\v, h1 => orFault h1 (map (, h1) (found retTy (Leaving worker.root) v)))
directCallStep _ _ _ _ _ _ _ _ _ _ hit = rewrite hit in Refl

export
0 tailTransferStep : (oracle : HostOracle) -> (prog : List FnGraph) -> (self, worker : FnGraph) ->
                     (siteId : UOpId) -> (home : RegionId) -> (args : List UOpId) ->
                     (vs : List Val) -> (h : Heap) ->
                     (0 hit : find (\f => f.fnId == worker.fnId) prog = Just worker) ->
                     nextWith oracle prog self (mkTermNode siteId home args (InstTailCall worker.fnId)).node vs h
                       = Leaves (StopFault (FaultMisplaced OpTailCall) h) (Become worker)
tailTransferStep _ _ _ _ _ _ _ _ _ hit = rewrite hit in Refl

0 finNoFault : {0 o : EvalOutcome} -> Finished o -> NoMachineFault o
finNoFault FinRet   = ()
finNoFault FinExit  = ()
finNoFault FinCrash = ()

0 finishedUnique : {0 o : EvalOutcome} -> (a, b : Finished o) -> a = b
finishedUnique FinRet   FinRet   = Refl
finishedUnique FinExit  FinExit  = Refl
finishedUnique FinCrash FinCrash = Refl

export
0 matchObsToTracePrefixes : {0 o1, o2 : EvalOutcome} -> {0 f1 : Finished o1} -> {0 f2 : Finished o2} ->
                            MatchObs o1 o2 f1 f2 ->
                            (ObsTracePrefix (OutcomeHeap o1) (OutcomeHeap o2),
                             ObsTracePrefix (OutcomeHeap o2) (OutcomeHeap o1))
matchObsToTracePrefixes {f1 = FinRet} {f2 = FinRet} (bij ** (he, _, _, _)) =
  ( (bij ** heapTrace _ ** [] ** (heapEquivToStateBij he, he.traceEq, appendNilRightNeutral _))
  , (symAddrRel bij ** heapTrace _ ** [] ** (stateBijSym (heapEquivToStateBij he), all2Sym obsEventSym he.traceEq, appendNilRightNeutral _)) )
matchObsToTracePrefixes {f1 = FinExit} {f2 = FinExit} (bij ** (sb, ev, _)) =
  ( (bij ** heapTrace _ ** [] ** (sb, ev, appendNilRightNeutral _))
  , (symAddrRel bij ** heapTrace _ ** [] ** (stateBijSym sb, all2Sym obsEventSym ev, appendNilRightNeutral _)) )
matchObsToTracePrefixes {f1 = FinCrash} {f2 = FinCrash} (bij ** (sb, ev, _, _)) =
  ( (bij ** heapTrace _ ** [] ** (sb, ev, appendNilRightNeutral _))
  , (symAddrRel bij ** heapTrace _ ** [] ** (stateBijSym sb, all2Sym obsEventSym ev, appendNilRightNeutral _)) )
matchObsToTracePrefixes {f1 = FinRet}   {f2 = FinExit}  m = absurd m
matchObsToTracePrefixes {f1 = FinRet}   {f2 = FinCrash} m = absurd m
matchObsToTracePrefixes {f1 = FinExit}  {f2 = FinRet}   m = absurd m
matchObsToTracePrefixes {f1 = FinExit}  {f2 = FinCrash} m = absurd m
matchObsToTracePrefixes {f1 = FinCrash} {f2 = FinRet}   m = absurd m
matchObsToTracePrefixes {f1 = FinCrash} {f2 = FinExit}  m = absurd m

public export
data StepOutcomeRel : EvalOutcome -> EvalOutcome -> Type where
  StepBothFuel : {0 h1, h2 : Heap} ->
                 (0 p12 : ObsTracePrefix h1 h2) -> (0 p21 : ObsTracePrefix h2 h1) ->
                 StepOutcomeRel (OutFault FaultOutOfFuel h1) (OutFault FaultOutOfFuel h2)
  StepBothFin  : {0 o1, o2 : EvalOutcome} ->
                 (fin1 : Finished o1) -> (fin2 : Finished o2) ->
                 (0 obs : MatchObs o1 o2 fin1 fin2) ->
                 StepOutcomeRel o1 o2

public export
record DirectCallerStepProof {0 ph1, ph2 : Phase} {0 imports : RustRegistry} {0 plain : List Nat}
                             (0 before : LinkedMod ph1 imports plain)
                             (0 after  : LinkedMod ph2 imports plain)
                             (0 callerBefore, callerAfter : FnGraph) where
  constructor MkDirectCallerStepProof
  0 noFaults : (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
               (args : List Val) -> (h : Heap) -> (0 entry : LegalEntry before.mod plain callerBefore args h) ->
               (k : Nat) -> (NoMachineFault (runFnWith oracle k before.mod.fns callerBefore args h),
                             NoMachineFault (runFnWith oracle k after.mod.fns callerAfter args h))
  0 fwdMatch : (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
               (args : List Val) -> (h : Heap) -> (0 entry : LegalEntry before.mod plain callerBefore args h) ->
               (k1 : Nat) -> (fin1 : Finished (runFnWith oracle k1 before.mod.fns callerBefore args h)) ->
               (k2 : Nat ** fin2 : Finished (runFnWith oracle k2 after.mod.fns callerAfter args h) **
                 MatchObs (runFnWith oracle k1 before.mod.fns callerBefore args h)
                          (runFnWith oracle k2 after.mod.fns callerAfter args h) fin1 fin2)
  0 bwdMatch : (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
               (args : List Val) -> (h : Heap) -> (0 entry : LegalEntry before.mod plain callerBefore args h) ->
               (k2 : Nat) -> (fin2 : Finished (runFnWith oracle k2 after.mod.fns callerAfter args h)) ->
               (k1 : Nat ** fin1 : Finished (runFnWith oracle k1 before.mod.fns callerBefore args h) **
                 MatchObs (runFnWith oracle k1 before.mod.fns callerBefore args h)
                          (runFnWith oracle k2 after.mod.fns callerAfter args h) fin1 fin2)
  0 traceFwd : (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
               (args : List Val) -> (h : Heap) -> (0 entry : LegalEntry before.mod plain callerBefore args h) ->
               (k1 : Nat) -> (k2 : Nat **
                 ObsTracePrefix (OutcomeHeap (runFnWith oracle k1 before.mod.fns callerBefore args h))
                                (OutcomeHeap (runFnWith oracle k2 after.mod.fns callerAfter args h)))
  0 traceBwd : (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
               (args : List Val) -> (h : Heap) -> (0 entry : LegalEntry before.mod plain callerBefore args h) ->
               (k2 : Nat) -> (k1 : Nat **
                 ObsTracePrefix (OutcomeHeap (runFnWith oracle k2 after.mod.fns callerAfter args h))
                                (OutcomeHeap (runFnWith oracle k1 before.mod.fns callerBefore args h)))

export
0 stepProofToFnModLaw : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
                        {0 before : LinkedMod ph1 imports plain} -> {0 after : LinkedMod ph2 imports plain} ->
                        {0 callerBefore, callerAfter : FnGraph} ->
                        DirectCallerStepProof before after callerBefore callerAfter ->
                        FnModLaw before after callerBefore callerAfter
stepProofToFnModLaw p oracle okO args h entry =
  ( p.noFaults oracle okO args h entry
  , p.fwdMatch oracle okO args h entry
  , p.bwdMatch oracle okO args h entry
  , p.traceFwd oracle okO args h entry
  , p.traceBwd oracle okO args h entry )

export
0 fnModLawToStepProof : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
                        {0 before : LinkedMod ph1 imports plain} -> {0 after : LinkedMod ph2 imports plain} ->
                        {0 f1, f2 : FnGraph} ->
                        FnModLaw before after f1 f2 ->
                        DirectCallerStepProof before after f1 f2
fnModLawToStepProof law =
  MkDirectCallerStepProof
    (\oracle, okO, args, h, entry => let (nf, _, _, _, _) = law oracle okO args h entry in nf)
    (\oracle, okO, args, h, entry => let (_, fw, _, _, _) = law oracle okO args h entry in fw)
    (\oracle, okO, args, h, entry => let (_, _, bw, _, _) = law oracle okO args h entry in bw)
    (\oracle, okO, args, h, entry => let (_, _, _, tf, _) = law oracle okO args h entry in tf)
    (\oracle, okO, args, h, entry => let (_, _, _, _, tb) = law oracle okO args h entry in tb)

export
0 stepProofToRootObs : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
                       {0 before : LinkedMod ph1 imports plain} -> {0 after : LinkedMod ph2 imports plain} ->
                       {0 callerBefore, callerAfter : FnGraph} ->
                       Elem callerBefore before.mod.fns ->
                       DirectCallerStepProof before after callerBefore callerAfter ->
                       ModFnPairObs imports plain before.mod after.mod (Just callerBefore) (Just callerAfter)
stepProofToRootObs el p = fnModLawToRootObs el (stepProofToFnModLaw p)

0 stepRelNoFault : {0 o1, o2 : EvalOutcome} -> StepOutcomeRel o1 o2 -> (NoMachineFault o1, NoMachineFault o2)
stepRelNoFault (StepBothFuel _ _)    = ((), ())
stepRelNoFault (StepBothFin f1 f2 _) = (finNoFault f1, finNoFault f2)

0 stepRelFwd : {0 o1, o2 : EvalOutcome} -> StepOutcomeRel o1 o2 -> (fin1 : Finished o1) ->
               (fin2 : Finished o2 ** MatchObs o1 o2 fin1 fin2)
stepRelFwd (StepBothFuel _ _)      fin1 = absurd (noFinAtFuel Refl fin1)
stepRelFwd (StepBothFin f1 f2 obs) fin1 = case finishedUnique fin1 f1 of Refl => (f2 ** obs)

0 stepRelBwd : {0 o1, o2 : EvalOutcome} -> StepOutcomeRel o1 o2 -> (fin2 : Finished o2) ->
               (fin1 : Finished o1 ** MatchObs o1 o2 fin1 fin2)
stepRelBwd (StepBothFuel _ _)      fin2 = absurd (noFinAtFuel Refl fin2)
stepRelBwd (StepBothFin f1 f2 obs) fin2 = case finishedUnique fin2 f2 of Refl => (f1 ** obs)

0 stepRelTraceFwd : {0 o1, o2 : EvalOutcome} -> StepOutcomeRel o1 o2 -> ObsTracePrefix (OutcomeHeap o1) (OutcomeHeap o2)
stepRelTraceFwd (StepBothFuel p12 _)  = p12
stepRelTraceFwd (StepBothFin _ _ obs) = fst (matchObsToTracePrefixes obs)

0 stepRelTraceBwd : {0 o1, o2 : EvalOutcome} -> StepOutcomeRel o1 o2 -> ObsTracePrefix (OutcomeHeap o2) (OutcomeHeap o1)
stepRelTraceBwd (StepBothFuel _ p21)  = p21
stepRelTraceBwd (StepBothFin _ _ obs) = snd (matchObsToTracePrefixes obs)

export
0 directCallerFromStepPair :
  {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
  {0 before : LinkedMod ph1 imports plain} -> {0 after : LinkedMod ph2 imports plain} ->
  {0 callerBefore, callerAfter : FnGraph} ->
  (0 rel : (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
           (args : List Val) -> (h : Heap) -> (0 entry : LegalEntry before.mod plain callerBefore args h) ->
           (k : Nat) -> StepOutcomeRel (runFnWith oracle k before.mod.fns callerBefore args h)
                                       (runFnWith oracle k after.mod.fns callerAfter args h)) ->
  DirectCallerStepProof before after callerBefore callerAfter
directCallerFromStepPair rel =
  MkDirectCallerStepProof
    (\oracle, okO, args, h, entry, k => stepRelNoFault (rel oracle okO args h entry k))
    (\oracle, okO, args, h, entry, k, fin1 => let (f2 ** obs) = stepRelFwd (rel oracle okO args h entry k) fin1 in (k ** f2 ** obs))
    (\oracle, okO, args, h, entry, k, fin2 => let (f1 ** obs) = stepRelBwd (rel oracle okO args h entry k) fin2 in (k ** f1 ** obs))
    (\oracle, okO, args, h, entry, k => (k ** stepRelTraceFwd (rel oracle okO args h entry k)))
    (\oracle, okO, args, h, entry, k => (k ** stepRelTraceBwd (rel oracle okO args h entry k)))

0 outFaultHeapInj : {0 h1, h2 : Heap} -> OutFault FaultOutOfFuel h1 = OutFault FaultOutOfFuel h2 -> h1 = h2
outFaultHeapInj Refl = Refl

export
0 directCallerFromShiftedStep :
  {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
  {0 before : LinkedMod ph1 imports plain} -> {0 after : LinkedMod ph2 imports plain} ->
  {0 callerBefore, callerAfter : FnGraph} ->
  (0 atZero : (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
              (args : List Val) -> (h : Heap) -> (0 entry : LegalEntry before.mod plain callerBefore args h) ->
              (h0 : Heap ** (runFnWith oracle Z before.mod.fns callerBefore args h = OutFault FaultOutOfFuel h0,
                             ObsTracePrefix h0 (OutcomeHeap (runFnWith oracle Z after.mod.fns callerAfter args h))))) ->
  (0 shifted : (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
               (args : List Val) -> (h : Heap) -> (0 entry : LegalEntry before.mod plain callerBefore args h) ->
               (k : Nat) -> StepOutcomeRel (runFnWith oracle (S k) before.mod.fns callerBefore args h)
                                           (runFnWith oracle k after.mod.fns callerAfter args h)) ->
  DirectCallerStepProof before after callerBefore callerAfter
directCallerFromShiftedStep atZero shifted =
  MkDirectCallerStepProof
    (\oracle, okO, args, h, entry, k =>
      ( case k of
          Z   => ()
          S j => fst (stepRelNoFault (shifted oracle okO args h entry j))
      , snd (stepRelNoFault (shifted oracle okO args h entry k)) ))
    (\oracle, okO, args, h, entry, k1, fin1 => case k1 of
      Z   => let (_ ** (eqZ, _)) = atZero oracle okO args h entry in absurd (noFinAtFuel eqZ fin1)
      S j => let (f2 ** obs) = stepRelFwd (shifted oracle okO args h entry j) fin1 in (j ** f2 ** obs))
    (\oracle, okO, args, h, entry, k2, fin2 =>
      let (f1 ** obs) = stepRelBwd (shifted oracle okO args h entry k2) fin2 in (S k2 ** f1 ** obs))
    (\oracle, okO, args, h, entry, k1 => case k1 of
      Z   => let (h0 ** (eqZ, prefZ)) = atZero oracle okO args h entry
                 0 hEq : Equal h0 h
                 hEq = sym (outFaultHeapInj eqZ)
             in (Z ** replace {p = \x => ObsTracePrefix x (OutcomeHeap (runFnWith oracle Z after.mod.fns callerAfter args h))} hEq prefZ)
      S j => (j ** stepRelTraceFwd (shifted oracle okO args h entry j)))
    (\oracle, okO, args, h, entry, k2 => (S k2 ** stepRelTraceBwd (shifted oracle okO args h entry k2)))

public export
data OtherRootEv : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 pl : List Nat} ->
                   (0 before : LinkedMod ph1 imports pl) ->
                   (0 after  : LinkedMod ph2 imports pl) ->
                   (0 rid : FnId) -> Type where
  UnchangedRootEv : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 pl : List Nat} ->
                    {0 before : LinkedMod ph1 imports pl} ->
                    {0 after  : LinkedMod ph2 imports pl} ->
                    {0 rid : FnId} ->
                    (0 f : FnGraph) ->
                    (0 hitB : find (\x => x.fnId == rid) before.mod.fns = Just f) ->
                    (0 hitA : find (\x => x.fnId == rid) after.mod.fns = Just f) ->
                    (0 ok : (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
                            (args : List Val) -> (h : Heap) -> (0 entry : RootEntryOk pl before.mod f args h) ->
                            (k : Nat) -> (NoMachineFault (runFnWith oracle k before.mod.fns f args h),
                                          OutcomeClosed (runFnWith oracle k before.mod.fns f args h))) ->
                    (0 sameSteps : (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
                                   (args : List Val) -> (h : Heap) -> (0 entry : RootEntryOk pl before.mod f args h) ->
                                   (k : Nat) -> runFnWith oracle k before.mod.fns f args h = runFnWith oracle k after.mod.fns f args h) ->
                    OtherRootEv before after rid
  StepRootEv      : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 pl : List Nat} ->
                    {0 before : LinkedMod ph1 imports pl} ->
                    {0 after  : LinkedMod ph2 imports pl} ->
                    {0 rid : FnId} ->
                    (0 f1, f2 : FnGraph) ->
                    (0 hitB : find (\x => x.fnId == rid) before.mod.fns = Just f1) ->
                    (0 hitA : find (\x => x.fnId == rid) after.mod.fns = Just f2) ->
                    (0 specsEq : RootParamSpecs f2 = RootParamSpecs f1) ->
                    (0 retEq : f2.retTy = f1.retTy) ->
                    (0 steps : DirectCallerStepProof before after f1 f2) ->
                    OtherRootEv before after rid

0 otherRootToPairSim : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
                       {0 before : LinkedMod ph1 imports plain} -> {0 after : LinkedMod ph2 imports plain} ->
                       {0 rid : FnId} -> OtherRootEv before after rid ->
                       ModFnPairSim imports plain before.mod after.mod
                         (find (\x => x.fnId == rid) before.mod.fns)
                         (find (\x => x.fnId == rid) after.mod.fns)
otherRootToPairSim (UnchangedRootEv _ hitB hitA ok same) =
  rewrite hitB in rewrite hitA in
    (Refl, Refl, \oracle, okO, args, h, entry => runsSameSteps (ok oracle okO args h entry) (same oracle okO args h entry))
otherRootToPairSim (StepRootEv _ _ hitB hitA specsEq retEq steps) =
  let 0 el = findElem (\x => x.fnId == rid) before.mod.fns hitB
  in rewrite hitB in rewrite hitA in fnModLawToPairSim specsEq retEq el (stepProofToFnModLaw steps)

-- Root-level contracts: `ModuleSim` is CONSTRUCTED from operational step evidence,
-- never assumed as a field (HQ 17:00 UTC).

public export
record DirectTransferContract {0 ph1, ph2 : Phase} {0 imports : RustRegistry} {0 plain : List Nat}
                              (0 before : LinkedMod ph1 imports plain)
                              (0 after  : LinkedMod ph2 imports plain)
                              (0 callerId, workerId : FnId)
                              (0 beforeSiteId, afterSiteId : UOpId)
                              (0 sid : Nat) (0 packRen : List (UOpId, UOpId)) where
  constructor MkDirectTransferContract
  0 sameRoots     : after.mod.roots = before.mod.roots
  0 sameSums      : after.mod.sums  = before.mod.sums
  0 soleObserver  : SoleObserver before.mod callerId workerId beforeSiteId
  0 tailEdge      : TailTransferEdge after.mod callerId workerId afterSiteId
  0 sitePackedOk  : lookup beforeSiteId packRen = Just afterSiteId
  0 workerBefore  : FnGraph
  0 workerAfter   : FnGraph
  0 callerBefore  : FnGraph
  0 callerAfter   : FnGraph
  0 workerBFound  : find (\f => f.fnId == workerId) before.mod.fns = Just workerBefore
  0 workerAFound  : find (\f => f.fnId == workerId) after.mod.fns  = Just workerAfter
  0 callerBFound  : find (\f => f.fnId == callerId) before.mod.fns = Just callerBefore
  0 callerAFound  : find (\f => f.fnId == callerId) after.mod.fns  = Just callerAfter
  0 callerSpecsEq : RootParamSpecs callerAfter = RootParamSpecs callerBefore
  0 rootRetFixed  : callerAfter.retTy = callerBefore.retTy
  0 workerOldSum  : workerBefore.retTy = TSum sid
  0 workerNewRet  : workerAfter.retTy = callerBefore.retTy
  0 workerNotSum  : (workerAfter.retTy == TSum sid) = False
  0 noRebuiltSum  : NoFreshSumAlloc sid workerAfter
  0 callerStepOk  : DirectCallerStepProof before after callerBefore callerAfter
  0 otherRootsOk  : (rid : FnId) -> Elem rid (forget before.mod.roots) -> Not (rid = callerId) ->
                    OtherRootEv before after rid

export
0 directTransferCallerLaw : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
                            {0 before : LinkedMod ph1 imports plain} -> {0 after : LinkedMod ph2 imports plain} ->
                            {0 callerId, workerId : FnId} -> {0 beforeSiteId, afterSiteId : UOpId} ->
                            {0 sid : Nat} -> {0 packRen : List (UOpId, UOpId)} ->
                            (c : DirectTransferContract before after callerId workerId beforeSiteId afterSiteId sid packRen) ->
                            FnModLaw before after c.callerBefore c.callerAfter
directTransferCallerLaw c = stepProofToFnModLaw c.callerStepOk

export
0 directTransferModuleSim : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
                            {0 before : LinkedMod ph1 imports plain} -> {0 after : LinkedMod ph2 imports plain} ->
                            {0 callerId, workerId : FnId} -> {0 beforeSiteId, afterSiteId : UOpId} ->
                            {0 sid : Nat} -> {0 packRen : List (UOpId, UOpId)} ->
                            DirectTransferContract before after callerId workerId beforeSiteId afterSiteId sid packRen ->
                            ModuleSim before after
directTransferModuleSim c =
  MkModuleSim c.sameRoots c.sameSums $ \rid, isRoot =>
    case decEq rid callerId of
      Yes eq =>
        let 0 el = findElem (\f => f.fnId == callerId) before.mod.fns c.callerBFound
        in rewrite eq in rewrite c.callerBFound in rewrite c.callerAFound in
             fnModLawToPairSim c.callerSpecsEq c.rootRetFixed el (stepProofToFnModLaw c.callerStepOk)
      No neq => otherRootToPairSim (c.otherRootsOk rid isRoot neq)

export
0 directTransferObs : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
                      {0 before : LinkedMod ph1 imports plain} -> {0 after : LinkedMod ph2 imports plain} ->
                      {0 callerId, workerId : FnId} -> {0 beforeSiteId, afterSiteId : UOpId} ->
                      {0 sid : Nat} -> {0 packRen : List (UOpId, UOpId)} ->
                      DirectTransferContract before after callerId workerId beforeSiteId afterSiteId sid packRen ->
                      LinkedModuleObs before after
directTransferObs c = liftModuleSim (directTransferModuleSim c)

public export
record FoldSynthesisContract {0 ph1, ph2 : Phase} {0 imports : RustRegistry} {0 plain : List Nat}
                             (0 before : LinkedMod ph1 imports plain)
                             (0 after  : LinkedMod ph2 imports plain)
                             (0 foldWorkerId : FnId) (0 sid : Nat) where
  constructor MkFoldSynthesisContract
  0 sameRoots    : after.mod.roots = before.mod.roots
  0 sameSums     : after.mod.sums  = before.mod.sums
  0 nonRoot      : Not (Elem foldWorkerId (forget after.mod.roots))
  0 foldWorker   : FnGraph
  0 workerFound  : find (\f => f.fnId == foldWorkerId) after.mod.fns = Just foldWorker
  0 workerNotSum : (foldWorker.retTy == TSum sid) = False
  0 noRebuiltSum : NoFreshSumAlloc sid foldWorker
  0 rootsStepOk  : (rid : FnId) -> Elem rid (forget before.mod.roots) -> OtherRootEv before after rid

export
0 foldSynthesisModuleSim : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
                           {0 before : LinkedMod ph1 imports plain} -> {0 after : LinkedMod ph2 imports plain} ->
                           {0 foldWorkerId : FnId} -> {0 sid : Nat} ->
                           FoldSynthesisContract before after foldWorkerId sid ->
                           ModuleSim before after
foldSynthesisModuleSim c =
  MkModuleSim c.sameRoots c.sameSums (\rid, isRoot => otherRootToPairSim (c.rootsStepOk rid isRoot))

export
0 foldSynthesisObs : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
                     {0 before : LinkedMod ph1 imports plain} -> {0 after : LinkedMod ph2 imports plain} ->
                     {0 foldWorkerId : FnId} -> {0 sid : Nat} ->
                     FoldSynthesisContract before after foldWorkerId sid ->
                     LinkedModuleObs before after
foldSynthesisObs c = liftModuleSim (foldSynthesisModuleSim c)

export
0 untouchedModuleObs : {0 ph : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
                       (0 m : LinkedMod ph imports plain) ->
                       (0 hasRoots : (rid : FnId) -> Elem rid (forget m.mod.roots) -> (f : FnGraph ** find (\x => x.fnId == rid) m.mod.fns = Just f)) ->
                       (0 nf : (rid : FnId) -> (0 isRoot : Elem rid (forget m.mod.roots)) ->
                               (f : FnGraph) -> find (\x => x.fnId == rid) m.mod.fns = Just f ->
                               (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
                               (args : List Val) -> (h : Heap) -> (0 entry : RootEntryOk plain m.mod f args h) ->
                               (k : Nat) -> (NoMachineFault (runFnWith oracle k m.mod.fns f args h), OutcomeClosed (runFnWith oracle k m.mod.fns f args h))) ->
                       LinkedModuleObs m m
untouchedModuleObs m hasRoots nf = liftModuleSim (modSimRefl m hasRoots nf)

export
0 liftModSimTrans : {0 ph1, ph2, ph3 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
                    {0 m1 : LinkedMod ph1 imports plain} -> {0 m2 : LinkedMod ph2 imports plain} -> {0 m3 : LinkedMod ph3 imports plain} ->
                    ModuleSim m1 m2 -> ModuleSim m2 m3 -> LinkedModuleObs m1 m3
liftModSimTrans s1 s2 = liftModuleSim (modSimTrans s1 s2)
