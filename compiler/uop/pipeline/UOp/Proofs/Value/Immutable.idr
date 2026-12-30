-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A maximal closed table agrees with recursive immutability inspection.
module UOp.Proofs.Value.Immutable

import Data.Maybe
import Data.Nat
import Decidable.Equality
import UOp.Proofs.Value.Visit
import UOp.SumIndex
import UOp.Types

%default total

public export
0 immutableResultLaws :
  let e1    = MkTypeEnv [MkSumMeta 0 [[TBool, TBool]] False]
      e2    = MkTypeEnv [MkSumMeta 0 [[TBool, TBool]] False, MkSumMeta 99 [[TBuilder]] False]
      e2Bad = MkTypeEnv [MkSumMeta 0 [[TBool, TBool]] False, MkSumMeta 99 [[TIORef TBool]] False]
      eRec  = MkTypeEnv [MkSumMeta 0 [[], [TInt W64 Signed, TSum 0]] False]
      eMut  = MkTypeEnv [MkSumMeta 0 [[TSum 1]] False, MkSumMeta 1 [[TIORef TBool]] False]
      eEve  = MkTypeEnv [MkSumMeta 0 [[], [TSum 1]] False, MkSumMeta 1 [[TSum 0]] False]
      eCyc  = MkTypeEnv [MkSumMeta 0 [[TSum 1]] False, MkSumMeta 1 [[TSum 0, TIORef TBool]] False]
      eBuf  = MkTypeEnv [MkSumMeta 0 [[TBuffer]] False]
      eLArr = MkTypeEnv [MkSumMeta 0 [[TLArray 1 (TInt W64 Signed)]] False]
      eIArr = MkTypeEnv [MkSumMeta 0 [[TIOArray TBool]] False]
      eArr  = MkTypeEnv [MkSumMeta 0 [[TArray 1 (TInt W64 Signed)]] False]
      eClos = MkTypeEnv [MkSumMeta 0 [[TClosure 0]] False]
      eBld  = MkTypeEnv [MkSumMeta 0 [[TBuilder]] False]
      eHole = MkTypeEnv [MkSumMeta 0 [[THolePtr TUnit]] False]
      eTok  = MkTypeEnv [MkSumMeta 0 [[TReuseTok]] False]
      eSp   = MkTypeEnv [MkSumMeta 1000 [[TBool, TSum 50000]] False, MkSumMeta 50000 [[], [TInt W64 Signed, TSum 1000]] False, MkSumMeta 7 [[TIORef TBool]] False]
      eSpC  = MkTypeEnv [MkSumMeta 100 [[TSum 200]] False, MkSumMeta 200 [[TSum 300]] False, MkSumMeta 300 [[TSum 100, TIORef TBool]] False]
  in (isImmutableResultTy e1 (TSum 0) = True,
      isImmutableResultTy e2 (TSum 0) = True,
      isImmutableResultTy eRec (TSum 0) = True,
      isImmutableResultTy e1 (TProd [TBool, TBool, TBig, TStr]) = True,
      isImmutableResultTy e1 (TMemo (TSum 0)) = True,
      isImmutableResultTy eMut (TSum 0) = False,
      isImmutableResultTy e1 (TSum 42) = False,
      isImmutableResultTy e1 (TMemo TBuffer) = False,
      isImmutableResultTy e1 (TProd [TBool, TIORef TBool]) = False,
      isImmutableResultTy e1 (TArray 1 (TInt W64 Signed)) = False,
      isImmutableResultTy e1 (TLArray 1 (TInt W64 Signed)) = False,
      isImmutableResultTy e1 (TClosure 0) = False,
      isImmutableResultTy e1 (TFin 0) = False,
      isImmutableResultTy e1 (TVec 0 (TInt W32 Signed)) = False,
      isImmutableResultTy eEve (TSum 0) = True,
      isImmutableResultTy eEve (TSum 1) = True,
      isImmutableResultTy eEve (TProd [TSum 0, TSum 1]) = True,
      isImmutableResultTy e1 (TProd [TSum 0, TSum 0]) = True,
      isImmutableResultTy e2Bad (TProd [TSum 0, TSum 0]) = True,
      isImmutableResultTy eCyc (TSum 0) = False,
      isImmutableResultTy eCyc (TSum 1) = False,
      isImmutableResultTy eBuf (TSum 0) = False,
      isImmutableResultTy eLArr (TSum 0) = False,
      isImmutableResultTy eIArr (TSum 0) = False,
      isImmutableResultTy eArr (TSum 0) = False,
      isImmutableResultTy eClos (TSum 0) = False,
      isImmutableResultTy eBld (TSum 0) = False,
      isImmutableResultTy eHole (TSum 0) = False,
      isImmutableResultTy eTok (TSum 0) = False,
      isImmutableResultTy e1 (TProd [TBool, TSum 42]) = False,
      isImmutableResultTy e1 (TMemo (TSum 42)) = False,
      isImmutableResultTy eSp (TSum 1000) = True,
      isImmutableResultTy eSp (TSum 50000) = True,
      isImmutableResultTy eSp (TProd [TSum 1000, TSum 50000]) = True,
      isImmutableResultTy eSp (TSum 7) = False,
      isImmutableResultTy eSpC (TSum 100) = False,
      isImmutableResultTy eSpC (TSum 200) = False,
      isImmutableResultTy eSpC (TSum 300) = False)
immutableResultLaws =
  (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl,
   Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl,
   Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl,
   Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl)

0 elemAppendOr : (a : Nat) -> (xs, ys : List Nat) -> elem a (xs ++ ys) = True ->
                 Either (elem a xs = True) (elem a ys = True)
elemAppendOr _ [] _ h = Right h
elemAppendOr a (x :: xs) ys h with (a == x)
  _ | True  = Left Refl
  _ | False = elemAppendOr a xs ys h

0 countUnvisited : List SumMeta -> List Nat -> Nat
countUnvisited []        _    = Z
countUnvisited (s :: ss) seen =
  if elem s.sumId seen then countUnvisited ss seen else S (countUnvisited ss seen)

0 countUnvisitedNil : (ss : List SumMeta) -> countUnvisited ss Prelude.Nil = length ss
countUnvisitedNil []        = Refl
countUnvisitedNil (_ :: ss) = cong S (countUnvisitedNil ss)

0 countUnvisitedMono : (ss : List SumMeta) -> (a, b : List Nat) -> Subset a b ->
                       LTE (countUnvisited ss b) (countUnvisited ss a)
countUnvisitedMono []        _ _ _   = LTEZero
countUnvisitedMono (s :: ss) a b sub with (elem s.sumId a) proof ea
  _ | True  = rewrite sub s.sumId ea in countUnvisitedMono ss a b sub
  _ | False with (elem s.sumId b)
    _ | True  = lteSuccRight (countUnvisitedMono ss a b sub)
    _ | False = LTESucc (countUnvisitedMono ss a b sub)

0 countUnvisitedStrict : (ss : List SumMeta) -> (sid : Nat) -> (seen : List Nat) -> (sm : SumMeta) ->
                         lookupSum sid ss = Just sm -> elem sid seen = False ->
                         LTE (S (countUnvisited ss (sid :: seen))) (countUnvisited ss seen)
countUnvisitedStrict []        _   _    _  lk _    = absurd lk
countUnvisitedStrict (s :: ss) sid seen sm lk notS with (s.sumId == sid) proof eq
  _ | True =
    rewrite natEqSound s.sumId sid eq in
    rewrite notS in
    LTESucc (countUnvisitedMono ss seen (sid :: seen) (subCons sid))
  _ | False =
    let ih = countUnvisitedStrict ss sid seen sm lk notS
    in case decBoolVal (elem s.sumId seen) of
         Left yes => rewrite yes in ih
         Right no => rewrite no in LTESucc ih

0 lookupSumAppendJust : (sid : Nat) -> (xs, ys : List SumMeta) -> (sm : SumMeta) ->
                        lookupSum sid xs = Just sm -> lookupSum sid (xs ++ ys) = Just sm
lookupSumAppendJust _   []        _  _  lk = absurd lk
lookupSumAppendJust sid (s :: ss) ys sm lk with (s.sumId == sid)
  _ | True  = lk
  _ | False = lookupSumAppendJust sid ss ys sm lk

public export
0 sumTableVisit : (Nat -> Bool) -> Nat -> () -> Maybe ()
sumTableVisit okSum sid _ = if okSum sid then Just () else Nothing

public export
0 ClosedSumTable : Reachability -> TypeEnv -> (Nat -> Bool) -> Type
ClosedSumTable k env okSum =
  (sid : Nat) -> okSum sid = True ->
  (sm : SumMeta ** (lookupSum sid env.sums = Just sm,
                    inspectSum k (sumTableVisit okSum) sm () = Just ()))

public export
0 MaximalSumTable : Reachability -> TypeEnv -> (Nat -> Bool) -> Type
MaximalSumTable k env okSum =
  (cand : Nat -> Bool) -> ClosedSumTable k env cand ->
  (sid : Nat) -> cand sid = True -> okSum sid = True

0 bindJustInv : (m : Maybe a) -> (f : a -> Maybe b) -> (y : b) ->
                (m >>= f) = Just y -> (x : a ** (m = Just x, f x = Just y))
bindJustInv Nothing  _ _ h = absurd h
bindJustInv (Just x) _ _ h = (x ** (Refl, h))

0 sumTableVisitJust : (p : Nat -> Bool) -> (sid : Nat) -> (u : ()) ->
                      sumTableVisit p sid u = Just () -> p sid = True
sumTableVisitJust p sid _ h with (p sid)
  _ | True  = Refl
  _ | False = absurd h

0 sumTableVisitOfTrue : (p : Nat -> Bool) -> (sid : Nat) -> p sid = True ->
                        sumTableVisit p sid () = Just ()
sumTableVisitOfTrue p sid h = rewrite h in Refl

-- Single structural reduction of `inspectTy/Fields/Ctors ImmutableResult` via
-- `ImmDepsAt` + `immBind`, eliminating duplicated 27-case inductions and wrappers.
0 appAssoc : (xs, ys, zs : List a) -> (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
appAssoc []        _  _  = Refl
appAssoc (x :: xs) ys zs = cong (x ::) (appAssoc xs ys zs)

0 appNilR : (xs : List a) -> xs ++ Prelude.Nil = xs
appNilR []        = Refl
appNilR (x :: xs) = cong (x ::) (appNilR xs)

0 bindEq : (m : Maybe a) -> ((x : a) -> f x = g x) -> (m >>= f) = (m >>= g)
bindEq Nothing  _ = Refl
bindEq (Just x) h = h x

0 bindAssoc : (m : Maybe a) -> (f : a -> Maybe b) -> (g : b -> Maybe c) ->
              ((m >>= f) >>= g) = (m >>= (\x => f x >>= g))
bindAssoc Nothing  _ _ = Refl
bindAssoc (Just _) _ _ = Refl

0 runDeps : (Nat -> a -> Maybe a) -> List Nat -> a -> Maybe a
runDeps _ []        acc = Just acc
runDeps v (d :: ds) acc = runDeps v ds acc >>= v d

0 runDepsNilR : (v : Nat -> a -> Maybe a) -> (m : Maybe a) -> (m >>= runDeps v Prelude.Nil) = m
runDepsNilR _ Nothing  = Refl
runDepsNilR _ (Just _) = Refl

0 runDepsAppend : (v : Nat -> a -> Maybe a) -> (xs, ys : List Nat) -> (acc : a) ->
                  runDeps v (xs ++ ys) acc = (runDeps v ys acc >>= runDeps v xs)
runDepsAppend v []        ys acc = sym (runDepsNilR v (runDeps v ys acc))
runDepsAppend v (x :: xs) ys acc =
  rewrite runDepsAppend v xs ys acc in
  bindAssoc (runDeps v ys acc) (runDeps v xs) (v x)

0 runDepsExt : {0 a : Type} -> (v1, v2 : Nat -> a -> Maybe a) ->
               ((sid : Nat) -> (acc : a) -> v1 sid acc = v2 sid acc) ->
               (deps : List Nat) -> (acc : a) ->
               runDeps v1 deps acc = runDeps v2 deps acc
runDepsExt _ _ _ [] _ = Refl
runDepsExt v1 v2 ext (d :: ds) acc =
  rewrite runDepsExt v1 v2 ext ds acc in bindEq (runDeps v2 ds acc) (ext d)

0 runDepsTableSound : (p : Nat -> Bool) -> (deps : List Nat) ->
                      runDeps (sumTableVisit p) deps () = Just () ->
                      (d : Nat) -> elem d deps = True -> p d = True
runDepsTableSound _ []        _ _ el = absurd el
runDepsTableSound p (x :: xs) h d el =
  let (() ** (hxs, hx)) = bindJustInv (runDeps (sumTableVisit p) xs ()) (sumTableVisit p x) () h
  in case decEq d x of
       Yes eq => rewrite eq in sumTableVisitJust p x () hx
       No neq => runDepsTableSound p xs hxs d (notHeadEl d x xs neq el)

0 runDepsTableComplete : (p : Nat -> Bool) -> (deps : List Nat) ->
                         ((d : Nat) -> elem d deps = True -> p d = True) ->
                         runDeps (sumTableVisit p) deps () = Just ()
runDepsTableComplete _ []        _  = Refl
runDepsTableComplete p (x :: xs) ok =
  rewrite runDepsTableComplete p xs (\d, el => ok d (elemConsTail d x xs el)) in
  sumTableVisitOfTrue p x (ok x (elemConsHead x xs))

0 runDepsSimOk : (okSum : Nat -> Bool) -> {0 a : Type} -> {0 Inv : a -> Type} ->
                 (v : Nat -> a -> Maybe a) ->
                 ((sid : Nat) -> (acc : a) -> Inv acc -> okSum sid = True ->
                  (acc' : a ** (v sid acc = Just acc', Inv acc'))) ->
                 (deps : List Nat) -> ((d : Nat) -> elem d deps = True -> okSum d = True) ->
                 (acc : a) -> Inv acc -> (acc' : a ** (runDeps v deps acc = Just acc', Inv acc'))
runDepsSimOk _ _ _ [] _ acc inv = (acc ** (Refl, inv))
runDepsSimOk okSum v step (x :: xs) ok acc inv =
  let (mid ** (hxs, invM)) = runDepsSimOk okSum v step xs (\d, el => ok d (elemConsTail d x xs el)) acc inv
      (out ** (hx, invO)) = step x mid invM (ok x (elemConsHead x xs))
  in (out ** (rewrite hxs in hx, invO))

data ImmSubject = SubTy Ty | SubFields (List Ty) | SubCtors (List (List Ty))

0 inspectSub : Reachability -> (Nat -> a -> Maybe a) -> ImmSubject -> a -> Maybe a
inspectSub k v (SubTy t)      acc = inspectTy k v t acc
inspectSub k v (SubFields xs) acc = inspectFields k v xs acc
inspectSub k v (SubCtors cs)  acc = inspectCtors k v cs acc

0 ImmDepsAt : ImmSubject -> List Nat -> Type
ImmDepsAt s ds =
  Either
    (inspectSub ImmutableResult (\d, xs => Just (d :: xs)) s ds = Nothing,
     {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) -> inspectSub ImmutableResult v s acc = Nothing)
    (deps : List Nat **
     (inspectSub ImmutableResult (\d, xs => Just (d :: xs)) s ds = Just (deps ++ ds),
      {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) -> inspectSub ImmutableResult v s acc = runDeps v deps acc,
      (dom : Nat -> Bool) -> inspectSub (Undeclared (const True)) (sumTableVisit dom) s () = Just () ->
      (d : Nat) -> elem d deps = True -> dom d = True))

0 immCons :
  {0 s1, s2, s12 : ImmSubject} -> {0 ds : List Nat} ->
  (0 eqStep : (k : Reachability) -> {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) ->
              inspectSub k v s12 acc = (inspectSub k v s1 acc >>= inspectSub k v s2)) ->
  ImmDepsAt s1 ds ->
  ((d1 : List Nat) -> ImmDepsAt s2 (d1 ++ ds)) ->
  ImmDepsAt s12 ds
immCons {s1} {s2} {s12} {ds} eqStep (Left (hc1, hv1)) _ =
  Left (rewrite eqStep ImmutableResult (\d, xs => Just (d :: xs)) ds in rewrite hc1 in Refl,
        \v, acc => rewrite eqStep ImmutableResult v acc in rewrite hv1 v acc in Refl)
immCons {s1} {s2} {s12} {ds} eqStep (Right (d1 ** (hc1, hv1, hd1))) k = case k d1 of
  Left (hc2, hv2) =>
    Left (rewrite eqStep ImmutableResult (\d, xs => Just (d :: xs)) ds in rewrite hc1 in hc2,
          \v, acc => rewrite eqStep ImmutableResult v acc in rewrite hv1 v acc in bindNothing (runDeps v d1 acc) (hv2 v))
  Right (d2 ** (hc2, hv2, hd2)) =>
    Right (d2 ++ d1 **
      (rewrite eqStep ImmutableResult (\d, xs => Just (d :: xs)) ds in rewrite hc1 in rewrite hc2 in cong Just (sym (appAssoc d2 d1 ds)),
       \v, acc => rewrite eqStep ImmutableResult v acc in rewrite hv1 v acc in rewrite runDepsAppend v d2 d1 acc in bindEq (runDeps v d1 acc) (hv2 v),
       \dom, hd, d, el =>
         let (() ** (h1, h2)) = bindJustInv (inspectSub (Undeclared (const True)) (sumTableVisit dom) s1 ())
                                            (inspectSub (Undeclared (const True)) (sumTableVisit dom) s2) ()
                                            (rewrite sym (eqStep (Undeclared (const True)) (sumTableVisit dom) ()) in hd)
         in case elemAppendOr d d2 d1 el of
              Left l  => hd2 dom h2 d l
              Right r => hd1 dom h1 d r))

mutual
  0 inspectTyImmAsDeps : (t : Ty) -> (ds : List Nat) -> ImmDepsAt (SubTy t) ds
  inspectTyImmAsDeps (TSum sid) ds =
    Right ([sid] ** (Refl, \_, _ => Refl, \dom, hd, d, el =>
      case decEq d sid of
        Yes eq => rewrite eq in sumTableVisitJust dom sid () hd
        No neq => absurd (notHeadEl d sid [] neq el)))
  inspectTyImmAsDeps (TProd xs) ds = inspectFieldsImmAsDeps xs ds
  inspectTyImmAsDeps (TVec lanes t) ds with (lanes > 0)
    _ | True  = inspectTyImmAsDeps t ds
    _ | False = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps (TMemo t) ds = inspectTyImmAsDeps t ds
  inspectTyImmAsDeps (TFin b) ds with (isValidFinBound b)
    _ | True  = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
    _ | False = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps (TArray _ _) _  = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps (TLArray _ _) _ = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps (TClosure _) _  = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps TBuilder _      = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps TBuffer _       = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps (TIORef _) _    = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps (TIOArray _) _  = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps (THolePtr _) _  = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps TReuseTok _     = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps TUnit _         = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps TBool _         = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps (TInt _ _) _    = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps TF64 _          = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps TChar _         = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps TBig _          = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps TStr _          = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps TF32 _          = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps TF16 _          = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps TBF16 _         = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps TF8E4M3 _       = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps TF8E5M2 _       = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps (TPacked4 _) _  = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))

  0 inspectFieldsImmAsDeps : (xs : List Ty) -> (ds : List Nat) -> ImmDepsAt (SubFields xs) ds
  inspectFieldsImmAsDeps [] _ = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectFieldsImmAsDeps (x :: xs) ds =
    immCons {s1 = SubTy x} {s2 = SubFields xs} {s12 = SubFields (x :: xs)}
      (\k, v, acc => bindEq (inspectTy k v x acc) (\_ => Refl))
      (inspectTyImmAsDeps x ds) (\d1 => inspectFieldsImmAsDeps xs (d1 ++ ds))

  0 inspectCtorsImmAsDeps : (cs : List (List Ty)) -> (ds : List Nat) -> ImmDepsAt (SubCtors cs) ds
  inspectCtorsImmAsDeps [] _ = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectCtorsImmAsDeps (c :: cs) ds =
    immCons {s1 = SubFields c} {s2 = SubCtors cs} {s12 = SubCtors (c :: cs)}
      (\k, v, acc => bindEq (inspectFields k v c acc) (\_ => Refl))
      (inspectFieldsImmAsDeps c ds) (\d1 => inspectCtorsImmAsDeps cs (d1 ++ ds))

0 inspectSubImmAsDeps : (s : ImmSubject) -> (ds : List Nat) -> ImmDepsAt s ds
inspectSubImmAsDeps (SubTy t)      ds = inspectTyImmAsDeps t ds
inspectSubImmAsDeps (SubFields xs) ds = inspectFieldsImmAsDeps xs ds
inspectSubImmAsDeps (SubCtors cs)  ds = inspectCtorsImmAsDeps cs ds

-- Generic eliminators over `ImmSubject`
0 immDepsNone :
  (s : ImmSubject) ->
  inspectSub ImmutableResult (\d, ys => Just (d :: ys)) s Prelude.Nil = Nothing ->
  {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) ->
  inspectSub ImmutableResult v s acc = Nothing
immDepsNone s h v acc = case inspectSubImmAsDeps s Prelude.Nil of
  Left (_, hv) => hv v acc
  Right (_ ** (hc, _, _)) => absurd (trans (sym h) hc)

0 immDepsTable :
  (s : ImmSubject) -> (deps : List Nat) ->
  inspectSub ImmutableResult (\d, ys => Just (d :: ys)) s Prelude.Nil = Just deps ->
  (okSum : Nat -> Bool) ->
  (inspectSub ImmutableResult (sumTableVisit okSum) s () = Just () ->
     (d : Nat) -> elem d deps = True -> okSum d = True,
   ((d : Nat) -> elem d deps = True -> okSum d = True) ->
     inspectSub ImmutableResult (sumTableVisit okSum) s () = Just ())
immDepsTable s deps h okSum = case inspectSubImmAsDeps s Prelude.Nil of
  Left (hc, _) => absurd (trans (sym h) hc)
  Right (nd ** (hc, hv, _)) =>
    let eqD = trans (justEqInj (trans (sym h) hc)) (appNilR nd)
    in (\ok, d, el => runDepsTableSound okSum nd (rewrite sym (hv (sumTableVisit okSum) ()) in ok) d (rewrite sym eqD in el)
       ,\all => rewrite hv (sumTableVisit okSum) () in runDepsTableComplete okSum nd (\d, el => all d (rewrite eqD in el)))

0 immDepsMono :
  (s : ImmSubject) -> (p, q : Nat -> Bool) -> ((sid : Nat) -> p sid = True -> q sid = True) ->
  inspectSub ImmutableResult (sumTableVisit p) s () = Just () ->
  inspectSub ImmutableResult (sumTableVisit q) s () = Just ()
immDepsMono s p q pq h = case inspectSubImmAsDeps s Prelude.Nil of
  Left (_, hv) => absurd (trans (sym h) (hv (sumTableVisit p) ()))
  Right (nd ** (_, hv, _)) =>
    rewrite hv (sumTableVisit q) () in
    runDepsTableComplete q nd (\d, el => pq d (runDepsTableSound p nd (rewrite sym (hv (sumTableVisit p) ()) in h) d el))

0 immDepsAndDom :
  (s : ImmSubject) -> (p, dom : Nat -> Bool) ->
  inspectSub ImmutableResult (sumTableVisit p) s () = Just () ->
  inspectSub (Undeclared (const True)) (sumTableVisit dom) s () = Just () ->
  inspectSub ImmutableResult (sumTableVisit (\x => p x && dom x)) s () = Just ()
immDepsAndDom s p dom hp hd = case inspectSubImmAsDeps s Prelude.Nil of
  Left (_, hv) => absurd (trans (sym hp) (hv (sumTableVisit p) ()))
  Right (nd ** (_, hv, domOf)) =>
    rewrite hv (sumTableVisit (\x => p x && dom x)) () in
    runDepsTableComplete (\x => p x && dom x) nd (\d, el =>
      rewrite runDepsTableSound p nd (rewrite sym (hv (sumTableVisit p) ()) in hp) d el in
      domOf dom hd d el)

0 immDepsVisitorExt :
  (s : ImmSubject) -> {0 a : Type} -> (v1, v2 : Nat -> a -> Maybe a) ->
  ((sid : Nat) -> (acc : a) -> v1 sid acc = v2 sid acc) ->
  (acc : a) -> inspectSub ImmutableResult v1 s acc = inspectSub ImmutableResult v2 s acc
immDepsVisitorExt s v1 v2 ext acc = case inspectSubImmAsDeps s Prelude.Nil of
  Left (_, hv) => trans (hv v1 acc) (sym (hv v2 acc))
  Right (nd ** (_, hv, _)) =>
    trans (hv v1 acc) (trans (runDepsExt v1 v2 ext nd acc) (sym (hv v2 acc)))

public export
0 inspectCtorsImmDepsNone :
  (cs : List (List Ty)) ->
  inspectCtors ImmutableResult (\d, ys => Just (d :: ys)) cs Prelude.Nil = Nothing ->
  {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) ->
  inspectCtors ImmutableResult v cs acc = Nothing
inspectCtorsImmDepsNone cs = immDepsNone (SubCtors cs)

public export
0 inspectCtorsImmDepsTable :
  (cs : List (List Ty)) -> (deps : List Nat) ->
  inspectCtors ImmutableResult (\d, ys => Just (d :: ys)) cs Prelude.Nil = Just deps ->
  (okSum : Nat -> Bool) ->
  (inspectCtors ImmutableResult (sumTableVisit okSum) cs () = Just () ->
     (d : Nat) -> elem d deps = True -> okSum d = True,
   ((d : Nat) -> elem d deps = True -> okSum d = True) ->
     inspectCtors ImmutableResult (sumTableVisit okSum) cs () = Just ())
inspectCtorsImmDepsTable cs = immDepsTable (SubCtors cs)

public export
0 inspectTyImmDepsNone :
  (t : Ty) ->
  inspectTy ImmutableResult (\d, ys => Just (d :: ys)) t Prelude.Nil = Nothing ->
  {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) ->
  inspectTy ImmutableResult v t acc = Nothing
inspectTyImmDepsNone t = immDepsNone (SubTy t)

public export
0 inspectTyImmDepsTable :
  (t : Ty) -> (deps : List Nat) ->
  inspectTy ImmutableResult (\d, ys => Just (d :: ys)) t Prelude.Nil = Just deps ->
  (okSum : Nat -> Bool) ->
  (inspectTy ImmutableResult (sumTableVisit okSum) t () = Just () ->
     (d : Nat) -> elem d deps = True -> okSum d = True,
   ((d : Nat) -> elem d deps = True -> okSum d = True) ->
     inspectTy ImmutableResult (sumTableVisit okSum) t () = Just ())
inspectTyImmDepsTable t = immDepsTable (SubTy t)

-- Closure, maximality, and invariance theorems for `isImmutableResultTy`
0 ValidImmStep : TypeEnv -> List Nat -> List Nat -> Type
ValidImmStep env seen out =
  (Subset seen out,
   (u : Nat) -> elem u out = True -> elem u seen = False ->
   (sm : SumMeta ** (lookupSum u env.sums = Just sm,
                     inspectCtors ImmutableResult (sumTableVisit (\x => elem x out)) sm.ctors () = Just ())))

0 validImmStepRefl : ValidImmStep env seen seen
validImmStepRefl = (subRefl, \_, yin, yout => absurd (trans (sym yin) yout))

0 validImmStepTrans : ValidImmStep env a b -> ValidImmStep env b c -> ValidImmStep env a c
validImmStepTrans (subAB, clAB) (subBC, clBC) =
  (subTrans subAB subBC,
   \u, uc, notA => case decBoolVal (elem u b) of
     Left ub =>
       let (sm ** (lk, ins)) = clAB u ub notA
       in (sm ** (lk, immDepsMono (SubCtors sm.ctors) (\x => elem x b) (\x => elem x c) subBC ins))
     Right notB => clBC u uc notB)

0 runDepsVisitStep :
  (env : TypeEnv) -> (v : Nat -> List Nat -> Maybe (List Nat)) ->
  ((sid : Nat) -> (s, s' : List Nat) -> v sid s = Just s' -> (ValidImmStep env s s', elem sid s' = True)) ->
  (deps : List Nat) -> (seen, out : List Nat) ->
  runDeps v deps seen = Just out ->
  (ValidImmStep env seen out, (d : Nat) -> elem d deps = True -> elem d out = True)
runDepsVisitStep _ _ _ [] _ _ h = case h of Refl => (validImmStepRefl, \_, el => absurd el)
runDepsVisitStep env v vLaw (d :: ds) seen out h =
  let (mid ** (hds, hd)) = bindJustInv (runDeps v ds seen) (v d) out h
      (vs1, inDs) = runDepsVisitStep env v vLaw ds seen mid hds
      (vs2, inD) = vLaw d mid out hd
  in (validImmStepTrans vs1 vs2, \x, el => case decEq x d of
        Yes eq => rewrite eq in inD
        No neq => fst vs2 x (inDs x (notHeadEl x d ds neq el)))

0 visitSumImmSound :
  (env : TypeEnv) -> (fuel : List SumMeta) ->
  (sid : Nat) -> (seen, out : List Nat) ->
  visitSum ImmutableResult env fuel sid seen = Just out ->
  (ValidImmStep env seen out, elem sid out = True)
visitSumImmSound _ [] sid seen out h with (elem sid seen) proof el
  _ | True  = case h of Refl => (validImmStepRefl, el)
  _ | False = absurd h
visitSumImmSound env (_ :: rest) sid seen out h with (elem sid seen) proof el
  _ | True  = case h of Refl => (validImmStepRefl, el)
  _ | False =
    let (sm ** (lk, ins)) = bindJustInv (lookupSum sid env.sums) (\sm => inspectCtors ImmutableResult (visitSum ImmutableResult env rest) sm.ctors (sid :: seen)) out h
    in case inspectCtorsImmAsDeps sm.ctors Prelude.Nil of
         Left (_, hv) => absurd (trans (sym ins) (hv (visitSum ImmutableResult env rest) (sid :: seen)))
         Right (nd ** (_, hv, _)) =>
           let ((subOut, clOut), allIn) = runDepsVisitStep env (visitSum ImmutableResult env rest) (visitSumImmSound env rest) nd (sid :: seen) out (rewrite sym (hv (visitSum ImmutableResult env rest) (sid :: seen)) in ins)
               okSm = rewrite hv (sumTableVisit (\x => elem x out)) () in runDepsTableComplete (\x => elem x out) nd allIn
               clSeenOut : (u : Nat) -> elem u out = True -> elem u seen = False ->
                           (sm' : SumMeta ** (lookupSum u env.sums = Just sm', inspectCtors ImmutableResult (sumTableVisit (\x => elem x out)) sm'.ctors () = Just ()))
               clSeenOut u uIn uNotSeen = case decEq u sid of
                 Yes eqS => (sm ** (rewrite eqS in lk, okSm))
                 No  neq => clOut u uIn (elemConsFalse u sid seen neq uNotSeen)
           in ((\x, hx => subOut x (elemConsTail x sid seen hx), clSeenOut), subOut sid (elemConsHead sid seen))

0 visitSumImmComplete :
  (env : TypeEnv) -> (okSum : Nat -> Bool) ->
  ClosedSumTable ImmutableResult env okSum ->
  (fuel : List SumMeta) -> (sid : Nat) -> (seen : List Nat) ->
  LTE (countUnvisited env.sums seen) (length fuel) ->
  okSum sid = True ->
  (out : List Nat ** (visitSum ImmutableResult env fuel sid seen = Just out, Subset seen out))
visitSumImmComplete env okSum cl [] sid seen bud okSid with (elem sid seen) proof el
  _ | True  = (seen ** (Refl, subRefl))
  _ | False =
    let (sm ** (lk, _)) = cl sid okSid
    in absurd (transitive (countUnvisitedStrict env.sums sid seen sm lk el) bud)
visitSumImmComplete env okSum cl (_ :: rest) sid seen bud okSid with (elem sid seen) proof el
  _ | True  = (seen ** (Refl, subRefl))
  _ | False =
    let (sm ** (lk, okSm)) = cl sid okSid
        bud' = fromLteSucc (transitive (countUnvisitedStrict env.sums sid seen sm lk el) bud)
    in case inspectCtorsImmAsDeps sm.ctors Prelude.Nil of
         Left (_, hv) => absurd (trans (sym okSm) (hv (sumTableVisit okSum) ()))
         Right (nd ** (_, hv, _)) =>
           let okDeps = runDepsTableSound okSum nd (rewrite sym (hv (sumTableVisit okSum) ()) in okSm)
               Inv : List Nat -> Type
               Inv s = (Subset (sid :: seen) s, LTE (countUnvisited env.sums s) (length rest))
               step : (u : Nat) -> (s : List Nat) -> Inv s -> okSum u = True ->
                      (s' : List Nat ** (visitSum ImmutableResult env rest u s = Just s', Inv s'))
               step u s (subS, budS) okU =
                 let (s' ** (hv', subSS')) = visitSumImmComplete env okSum cl rest u s budS okU
                 in (s' ** (hv', (\x, hx => subSS' x (subS x hx), transitive (countUnvisitedMono env.sums s s' subSS') budS)))
           in case runDepsSimOk okSum (visitSum ImmutableResult env rest) step nd okDeps (sid :: seen) (\_, hx => hx, bud') of
                (out ** (hRun, (subOut, _))) =>
                  (out ** (rewrite lk in rewrite hv (visitSum ImmutableResult env rest) (sid :: seen) in hRun,
                           \x, hx => subOut x (elemConsTail x sid seen hx)))

0 inspectTyImmVisitClosed :
  (env : TypeEnv) -> (fuel : List SumMeta) ->
  (t : Ty) -> (final : List Nat) ->
  inspectTy ImmutableResult (visitSum ImmutableResult env fuel) t Prelude.Nil = Just final ->
  (ClosedSumTable ImmutableResult env (\x => elem x final), inspectTy ImmutableResult (sumTableVisit (\x => elem x final)) t () = Just ())
inspectTyImmVisitClosed env fuel t final h = case inspectTyImmAsDeps t Prelude.Nil of
  Left (_, hv) => absurd (trans (sym h) (hv (visitSum ImmutableResult env fuel) Prelude.Nil))
  Right (nd ** (_, hv, _)) =>
    let ((_, cl), allIn) = runDepsVisitStep env (visitSum ImmutableResult env fuel) (visitSumImmSound env fuel) nd Prelude.Nil final (rewrite sym (hv (visitSum ImmutableResult env fuel) Prelude.Nil) in h)
    in (\u, uIn => cl u uIn Refl, rewrite hv (sumTableVisit (\x => elem x final)) () in runDepsTableComplete (\x => elem x final) nd allIn)

0 closedTableImpliesImmutable :
  (env : TypeEnv) -> (okSum : Nat -> Bool) ->
  ClosedSumTable ImmutableResult env okSum ->
  (t : Ty) -> inspectTy ImmutableResult (sumTableVisit okSum) t () = Just () ->
  isImmutableResultTy env t = True
closedTableImpliesImmutable env okSum cl t okT = case inspectTyImmAsDeps t Prelude.Nil of
  Left (_, hv) => absurd (trans (sym okT) (hv (sumTableVisit okSum) ()))
  Right (nd ** (_, hv, _)) =>
    let okDeps = runDepsTableSound okSum nd (rewrite sym (hv (sumTableVisit okSum) ()) in okT)
        step : (sid : Nat) -> (s : List Nat) ->
               LTE (countUnvisited env.sums s) (length env.sums) -> okSum sid = True ->
               (s' : List Nat ** (visitSum ImmutableResult env env.sums sid s = Just s',
                                  LTE (countUnvisited env.sums s') (length env.sums)))
        step sid s bud okSid =
          let (s' ** (hv', sub)) = visitSumImmComplete env okSum cl env.sums sid s bud okSid
          in (s' ** (hv', transitive (countUnvisitedMono env.sums s s' sub) bud))
        init : LTE (countUnvisited env.sums Prelude.Nil) (length env.sums)
        init = rewrite countUnvisitedNil env.sums in reflexive
    in case runDepsSimOk okSum (visitSum ImmutableResult env env.sums) step nd okDeps Prelude.Nil init of
         (_ ** (hRun, _)) => rewrite hv (visitSum ImmutableResult env env.sums) Prelude.Nil in rewrite hRun in Refl

public export
0 immutableTableExact :
  (env : TypeEnv) -> (okSum : Nat -> Bool) ->
  ClosedSumTable ImmutableResult env okSum ->
  MaximalSumTable ImmutableResult env okSum ->
  (t : Ty) ->
  isJust (inspectTy ImmutableResult (sumTableVisit okSum) t ()) = isImmutableResultTy env t
immutableTableExact env okSum cl mx t with (inspectTy ImmutableResult (sumTableVisit okSum) t ()) proof ht
  _ | Just () with (inspectTy ImmutableResult (visitSum ImmutableResult env env.sums) t Prelude.Nil) proof hv
    _ | Just _  = Refl
    _ | Nothing = absurd (trans (sym (closedTableImpliesImmutable env okSum cl t ht)) (cong isJust hv))
  _ | Nothing with (inspectTy ImmutableResult (visitSum ImmutableResult env env.sums) t Prelude.Nil) proof hv
    _ | Nothing = Refl
    _ | Just final =
      let (clF, okF) = inspectTyImmVisitClosed env env.sums t final hv
      in absurd (trans (sym ht) (immDepsMono (SubTy t) (\x => elem x final) okSum (mx (\x => elem x final) clF) okF))

export
0 immutableVisitExact :
  (env : TypeEnv) -> (okSum : Nat -> Bool) ->
  ClosedSumTable ImmutableResult env okSum ->
  MaximalSumTable ImmutableResult env okSum ->
  (visit : Nat -> () -> Maybe ()) ->
  ((sid : Nat) -> (u : ()) -> visit sid u = sumTableVisit okSum sid u) ->
  (t : Ty) -> isJust (inspectTy ImmutableResult visit t ()) = isImmutableResultTy env t
immutableVisitExact env okSum cl mx visit eq t =
  trans (cong isJust (immDepsVisitorExt (SubTy t) visit (sumTableVisit okSum) eq ()))
        (immutableTableExact env okSum cl mx t)

public export
0 immutableResultAppendTrue :
  (env : TypeEnv) -> (extra : List SumMeta) -> (t : Ty) ->
  isImmutableResultTy env t = True ->
  isImmutableResultTy (MkTypeEnv (env.sums ++ extra)) t = True
immutableResultAppendTrue env extra t h with (inspectTy ImmutableResult (visitSum ImmutableResult env env.sums) t Prelude.Nil) proof hv
  _ | Nothing = absurd h
  _ | Just final =
    let (clF, okF) = inspectTyImmVisitClosed env env.sums t final hv
        clExt : ClosedSumTable ImmutableResult (MkTypeEnv (env.sums ++ extra)) (\x => elem x final)
        clExt sid sIn =
          let (sm ** (lk, okSm)) = clF sid sIn
          in (sm ** (lookupSumAppendJust sid env.sums extra sm lk, okSm))
    in closedTableImpliesImmutable (MkTypeEnv (env.sums ++ extra)) (\x => elem x final) clExt t okF

0 immutableResultEnvDir :
  (env1, env2 : TypeEnv) -> (dom : Nat -> Bool) -> (t : Ty) ->
  inspectTy (Undeclared (const True)) (sumTableVisit dom) t () = Just () ->
  ((u : Nat) -> dom u = True -> lookupSum u env1.sums = lookupSum u env2.sums) ->
  ((u : Nat) -> (sm : SumMeta) -> dom u = True -> lookupSum u env1.sums = Just sm ->
   inspectSum (Undeclared (const True)) (sumTableVisit dom) sm () = Just ()) ->
  isImmutableResultTy env1 t = True -> isImmutableResultTy env2 t = True
immutableResultEnvDir env1 env2 dom t tDom eqLk domCl h1 with (inspectTy ImmutableResult (visitSum ImmutableResult env1 env1.sums) t Prelude.Nil) proof hv
  _ | Nothing = absurd h1
  _ | Just final =
    let (clF, okF) = inspectTyImmVisitClosed env1 env1.sums t final hv
        clAnd : ClosedSumTable ImmutableResult env2 (\x => elem x final && dom x)
        clAnd u uAnd =
          let (uF, dU) = splitAndTrue uAnd
              (sm ** (lk1, okSm)) = clF u uF
          in (sm ** (rewrite sym (eqLk u dU) in lk1,
                     immDepsAndDom (SubCtors sm.ctors) (\x => elem x final) dom okSm (domCl u sm dU lk1)))
    in closedTableImpliesImmutable env2 (\x => elem x final && dom x) clAnd t
         (immDepsAndDom (SubTy t) (\x => elem x final) dom okF tDom)

public export
0 immutableResultEnvAgree :
  (env1, env2 : TypeEnv) -> (dom : Nat -> Bool) -> (t : Ty) ->
  inspectTy (Undeclared (const True)) (sumTableVisit dom) t () = Just () ->
  ((u : Nat) -> dom u = True -> lookupSum u env1.sums = lookupSum u env2.sums) ->
  ((u : Nat) -> (sm : SumMeta) -> dom u = True -> lookupSum u env1.sums = Just sm ->
   inspectSum (Undeclared (const True)) (sumTableVisit dom) sm () = Just ()) ->
  isImmutableResultTy env1 t = isImmutableResultTy env2 t
immutableResultEnvAgree env1 env2 dom t tDom eqLk domCl =
  let fwd = immutableResultEnvDir env1 env2 dom t tDom eqLk domCl
      bwd = immutableResultEnvDir env2 env1 dom t tDom
              (\u, d => sym (eqLk u d))
              (\u, sm, d, lk2 => domCl u sm d (rewrite eqLk u d in lk2))
  in case (decBoolVal (isImmutableResultTy env1 t), decBoolVal (isImmutableResultTy env2 t)) of
       (Left e1, Left e2)   => trans e1 (sym e2)
       (Right e1, Right e2) => trans e1 (sym e2)
       (Left e1, Right e2)  => absurd (trans (sym e2) (fwd e1))
       (Right e1, Left e2)  => absurd (trans (sym e1) (bwd e2))

public export
0 immutableResultRejectsOmittedSum :
  (env : TypeEnv) -> (sid : Nat) -> lookupSum sid env.sums = Nothing ->
  isImmutableResultTy env (TSum sid) = False
immutableResultRejectsOmittedSum (MkTypeEnv []) _ _ = Refl
immutableResultRejectsOmittedSum (MkTypeEnv (_ :: _)) _ lk = rewrite lk in Refl

public export
0 immutableResultRejectsMutableSum :
  (env : TypeEnv) -> (sid : Nat) -> (sm : SumMeta) ->
  lookupSum sid env.sums = Just sm ->
  inspectSum ImmutableResult (\_, _ => Just ()) sm () = Nothing ->
  isImmutableResultTy env (TSum sid) = False
immutableResultRejectsMutableSum (MkTypeEnv []) _ _ lk _ = absurd lk
immutableResultRejectsMutableSum (MkTypeEnv (s :: rest)) sid sm lk bad =
  case inspectCtorsImmAsDeps sm.ctors Prelude.Nil of
    Left (_, hv) => rewrite lk in rewrite hv (visitSum ImmutableResult (MkTypeEnv (s :: rest)) rest) [sid] in Refl
    Right (nd ** (_, hv, _)) =>
      absurd (trans (sym bad) (trans (hv (\_, _ => Just ()) ()) (runDepsTableComplete (\_ => True) nd (\_, _ => Refl))))
