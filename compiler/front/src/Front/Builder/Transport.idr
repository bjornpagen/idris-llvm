-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Track occurrence identities through body edits and prove the result preserves every recorded site.
module Front.Builder.Transport

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Hash.KT128
import UOp.Arena
import UOp.Typed
import UOp.Types
import UOp.Wire
import Front.Builder.Sequence

%default total

||| Distinguishes formal inputs (`Input` in `rgn.args`, not in `fg.nodes`),
||| produced instructions (`nd` in `fg.nodes`, carrying optional `InstField`
||| slot so sibling fields never conflate), and tail-position exits (`rgn.term`).
public export
data OccurrenceKind
  = OccFormal RegionId UOpId
  | OccNode RegionId UOpId (Maybe Nat)
  | OccTailExit RegionId UOpId

public export
Eq OccurrenceKind where
  OccFormal r1 u1    == OccFormal r2 u2    = r1 == r2 && u1 == u2
  OccNode r1 u1 f1   == OccNode r2 u2 f2   = r1 == r2 && u1 == u2 && f1 == f2
  OccTailExit r1 u1  == OccTailExit r2 u2  = r1 == r2 && u1 == u2
  _ == _ = False

public export
nodeFieldSlot : Instruction -> Maybe Nat
nodeFieldSlot (InstField _ _ fidx) = Just fidx
nodeFieldSlot _                    = Nothing

||| Licensed crossing subject bound to every lowered occurrence.
public export
record CarrierSubject where
  constructor MkCarrierSubject
  subjProducer     : Digest
  subjFamily       : Digest
  subjSubstitution : Digest
  subjOrder        : ConsOrder 4
  subjDirection    : BoundaryDirection
  subjTy           : Ty

public export
Eq CarrierSubject where
  a == b = a.subjProducer == b.subjProducer
        && a.subjFamily == b.subjFamily
        && a.subjSubstitution == b.subjSubstitution
        && a.subjOrder == b.subjOrder
        && a.subjDirection == b.subjDirection
        && a.subjTy == b.subjTy

||| Exact lowered occurrence origin carried from `Front.Builder` through
||| admission, serialization, and changed-body transport.
public export
record OccurrenceOrigin where
  constructor MkOccurrenceOrigin
  occFn      : FnId
  occRegion  : RegionId
  occOrdinal : Nat
  occDepth   : Nat
  occLoc     : Loc
  occSubject : CarrierSubject
  occDest    : CallDest
  occKind    : OccurrenceKind

public export
Eq OccurrenceOrigin where
  a == b = a.occFn == b.occFn
        && a.occRegion == b.occRegion
        && a.occOrdinal == b.occOrdinal
        && a.occDepth == b.occDepth
        && a.occLoc == b.occLoc
        && a.occSubject == b.occSubject
        && a.occDest == b.occDest
        && a.occKind == b.occKind

public export
occOperand : OccurrenceOrigin -> UOpId
occOperand orig = case orig.occKind of
  OccFormal _ u    => u
  OccNode _ u _    => u
  OccTailExit _ u  => u

public export
occField : OccurrenceOrigin -> Maybe Nat
occField orig = case orig.occKind of
  OccNode _ _ f => f
  _             => Nothing

||| Validate that an `OccurrenceOrigin` matches its owning `FnGraph`: exact
||| `fnId`, destination (`DestExpr` vs `DestTail`), defining region, lowered
||| type, and optional `InstField` slot.
public export
validOccurrence : FnGraph -> OccurrenceOrigin -> Bool
validOccurrence fg orig =
  fg.fnId == orig.occFn && case orig.occKind of
    OccFormal r u =>
      orig.occDest == DestExpr &&
      any (\rgn => rgn.rgnId == r && any (\a => a.argId == u && a.argTy == orig.occSubject.subjTy) rgn.args) fg.regions
    OccNode r u mField =>
      orig.occDest == DestExpr &&
      any (\nd => nd.nodeId == u && nd.home == r && nd.ty == orig.occSubject.subjTy && nodeFieldSlot nd.instr == mField) fg.nodes
    OccTailExit r u =>
      orig.occDest == DestTail &&
      any (\rgn => rgn.rgnId == r && rgn.term == u) fg.regions &&
      any (\nd => nd.nodeId == u && nd.home == r) fg.nodes

lookupArgIn : FnGraph -> RegionId -> UOpId -> Maybe BlockArg
lookupArgIn fg r u = lookupRegion r fg.regions >>= find (\a => a.argId == u) . (.args)

lookupNodeIn : FnGraph -> RegionId -> UOpId -> Maybe UOpNode
lookupNodeIn fg r u = find (\nd => nd.nodeId == u && nd.home == r) fg.nodes

||| Exact site identity between `before` and `after`: formal, node (incl.
||| `instr`, `src`, `ty`, `home`, `nodeFieldSlot`), or tail exit is unchanged.
public export
sitePreserved : FnGraph -> FnGraph -> OccurrenceKind -> Bool
sitePreserved before after (OccFormal r u) =
  case (lookupArgIn before r u, lookupArgIn after r u) of
    (Just a, Just b) => a == b
    _ => False
sitePreserved before after (OccNode r u f) =
  case (lookupNodeIn before r u, lookupNodeIn after r u) of
    (Just nb, Just na) => nodeFieldSlot nb.instr == f && nb == na
    _ => False
sitePreserved before after (OccTailExit r u) =
  case (lookupRegion r before.regions, lookupRegion r after.regions,
        lookupNodeIn before r u, lookupNodeIn after r u) of
    (Just rb, Just ra, Just nb, Just na) => rb.term == u && ra.term == u && nb == na
    _ => False

||| True when `u` is still referenced as an operand or terminator in `after`.
public export
operandReferenced : FnGraph -> UOpId -> Bool
operandReferenced after u =
  any (\nd => elem u nd.src) after.nodes || any (\r => r.term == u) after.regions

nodeRelocated : (FnId -> Either WireError FnId) -> UOpNode -> UOpNode -> Bool
nodeRelocated place nb na = case directCall nb of
  Nothing => nb == na
  Just ct => case place ct.callee of
    Right cal' => na == retargetCall nb cal' nb.src
    Left _ => False

||| Exact site identity under function-ID relocation `place`.
public export
siteRelocated : (FnId -> Either WireError FnId) -> FnGraph -> FnGraph -> OccurrenceKind -> Bool
siteRelocated _ before after (OccFormal r u) =
  case (lookupArgIn before r u, lookupArgIn after r u) of
    (Just a, Just b) => a == b
    _ => False
siteRelocated place before after (OccNode r u f) =
  case (lookupNodeIn before r u, lookupNodeIn after r u) of
    (Just nb, Just na) => nodeFieldSlot nb.instr == f && nodeRelocated place nb na
    _ => False
siteRelocated place before after (OccTailExit r u) =
  case (lookupRegion r before.regions, lookupRegion r after.regions,
        lookupNodeIn before r u, lookupNodeIn after r u) of
    (Just rb, Just ra, Just nb, Just na) =>
      rb.term == u && ra.term == u && nodeRelocated place nb na
    _ => False

||| Disjoint per-occurrence fate across a changed-body graph edit.
||| `UseSurvived` cannot rewrite a site, `UseReplaced` cannot be a no-op, and
||| `UseCloned` requires at least two distinct output sites.
public export
data UseFate
  = UseSurvived
  | UseReplaced OccurrenceKind
  | UseCloned OccurrenceKind OccurrenceKind (List OccurrenceKind)
  | UseEliminated

public export
Eq UseFate where
  UseSurvived == UseSurvived = True
  UseReplaced a == UseReplaced b = a == b
  UseCloned a1 a2 as == UseCloned b1 b2 bs = a1 == b1 && a2 == b2 && as == bs
  UseEliminated == UseEliminated = True
  _ == _ = False

public export
data TransportError
  = ErrWrongFn FnId FnId
  | ErrInvalidBefore OccurrenceOrigin
  | ErrMissingOrigin FnId RegionId Nat
  | ErrUnexpectedOrigin FnId RegionId Nat
  | ErrOriginMismatch OccurrenceOrigin OccurrenceOrigin
  | ErrInvalidAfter OccurrenceOrigin
  | ErrLiveEliminated OccurrenceOrigin
  | ErrDuplicateClone OccurrenceOrigin OccurrenceKind
  | ErrNotSurvived OccurrenceOrigin
  | ErrNotReplaced OccurrenceOrigin OccurrenceKind
  | ErrDuplicateOrigin OccurrenceOrigin

public export
Eq TransportError where
  ErrWrongFn a1 b1             == ErrWrongFn a2 b2             = a1 == a2 && b1 == b2
  ErrInvalidBefore a           == ErrInvalidBefore b           = a == b
  ErrMissingOrigin f1 r1 i1    == ErrMissingOrigin f2 r2 i2    = f1 == f2 && r1 == r2 && i1 == i2
  ErrUnexpectedOrigin f1 r1 i1 == ErrUnexpectedOrigin f2 r2 i2 = f1 == f2 && r1 == r2 && i1 == i2
  ErrOriginMismatch a1 b1      == ErrOriginMismatch a2 b2      = a1 == a2 && b1 == b2
  ErrInvalidAfter a            == ErrInvalidAfter b            = a == b
  ErrLiveEliminated a          == ErrLiveEliminated b          = a == b
  ErrDuplicateClone a1 k1      == ErrDuplicateClone a2 k2      = a1 == a2 && k1 == k2
  ErrNotSurvived a             == ErrNotSurvived b             = a == b
  ErrNotReplaced a1 k1         == ErrNotReplaced a2 k2         = a1 == a2 && k1 == k2
  ErrDuplicateOrigin a         == ErrDuplicateOrigin b         = a == b
  _ == _ = False

public export
Show TransportError where
  show (ErrWrongFn b a) = "occurrence transport fn mismatch: before=" ++ show b ++ ", after=" ++ show a
  show (ErrInvalidBefore o) = "invalid source occurrence at ord " ++ show o.occOrdinal
  show (ErrMissingOrigin f r i) = "missing fate for occurrence " ++ show (f, r, i)
  show (ErrUnexpectedOrigin f r i) = "unexpected fate for occurrence " ++ show (f, r, i)
  show (ErrOriginMismatch exp got) = "occurrence mismatch at ord " ++ show exp.occOrdinal ++ " (got " ++ show got.occOrdinal ++ ")"
  show (ErrInvalidAfter o) = "invalid transported occurrence at ord " ++ show o.occOrdinal
  show (ErrLiveEliminated o) = "eliminated occurrence still live at ord " ++ show o.occOrdinal
  show (ErrDuplicateClone o _) = "duplicate clone site at ord " ++ show o.occOrdinal
  show (ErrNotSurvived o) = "surviving occurrence changed or missing at ord " ++ show o.occOrdinal
  show (ErrNotReplaced o _) = "replaced occurrence unchanged at ord " ++ show o.occOrdinal
  show (ErrDuplicateOrigin o) = "duplicate occurrence origin at ord " ++ show o.occOrdinal

public export
OriginSiteKey : Type
OriginSiteKey = (RegionId, Nat, OccurrenceKind)

export
originSiteKey : OccurrenceOrigin -> OriginSiteKey
originSiteKey o = (o.occRegion, o.occOrdinal, o.occKind)

applyClonesE : (a -> OccurrenceOrigin) -> (OccurrenceKind -> a -> a) ->
               FnGraph -> a -> List OccurrenceKind -> List OriginSiteKey ->
               List OccurrenceKind -> Either TransportError (List a, List OriginSiteKey)
applyClonesE _ _ _ _ _ seenOut [] = Right ([], seenOut)
applyClonesE getOrig rebind after x localSeen seenOut (k :: ks) =
  let u = getOrig x in
  case elem k localSeen of
    True => Left (ErrDuplicateClone u k)
    False =>
      let x' = rebind k x
          o' = getOrig x'
          key' = originSiteKey o'
      in case validOccurrence after o' of
        False => Left (ErrInvalidAfter o')
        True => case elem key' seenOut of
          True => Left (ErrDuplicateOrigin o')
          False => case applyClonesE getOrig rebind after x (k :: localSeen) (key' :: seenOut) ks of
            Left err => Left err
            Right (rest, seenOut') => Right (x' :: rest, seenOut')

applyFateE : (a -> OccurrenceOrigin) -> (OccurrenceKind -> a -> a) ->
             FnGraph -> FnGraph -> a -> UseFate -> List OriginSiteKey ->
             Either TransportError (List a, List OriginSiteKey)
applyFateE getOrig _ before after x UseSurvived seenOut =
  let u = getOrig x
      key = originSiteKey u
  in case sitePreserved before after u.occKind && validOccurrence after u of
    False => Left (ErrNotSurvived u)
    True => case elem key seenOut of
      True => Left (ErrDuplicateOrigin u)
      False => Right ([x], key :: seenOut)
applyFateE getOrig rebind before after x (UseReplaced k') seenOut =
  let u = getOrig x in
  case k' == u.occKind && sitePreserved before after u.occKind of
    True => Left (ErrNotReplaced u k')
    False =>
      let x' = rebind k' x
          o' = getOrig x'
          key' = originSiteKey o'
      in case validOccurrence after o' of
        False => Left (ErrInvalidAfter o')
        True => case elem key' seenOut of
          True => Left (ErrDuplicateOrigin o')
          False => Right ([x'], key' :: seenOut)
applyFateE getOrig _ _ after x UseEliminated seenOut =
  let u = getOrig x in
  case not (validOccurrence after u) && not (operandReferenced after (occOperand u)) of
    True => Right ([], seenOut)
    False => Left (ErrLiveEliminated u)
applyFateE getOrig rebind _ after x (UseCloned k1 k2 ks) seenOut =
  applyClonesE getOrig rebind after x [] seenOut (k1 :: k2 :: ks)

transportEntriesGo : (a -> OccurrenceOrigin) -> (OccurrenceKind -> a -> a) ->
                     (before, after : FnGraph) -> List OriginSiteKey -> List OriginSiteKey ->
                     List a -> List (OccurrenceOrigin, UseFate) -> Either TransportError (List a)
transportEntriesGo _ _ _ _ _ _ [] [] = Right []
transportEntriesGo getOrig _ _ _ _ _ (x :: _) [] =
  let u = getOrig x in Left (ErrMissingOrigin u.occFn u.occRegion u.occOrdinal)
transportEntriesGo _ _ _ _ _ _ [] ((c, _) :: _) =
  Left (ErrUnexpectedOrigin c.occFn c.occRegion c.occOrdinal)
transportEntriesGo getOrig rebind before after seenIn seenOut (x :: xs) ((c, fate) :: fs) =
  let u = getOrig x
      key = originSiteKey u
  in case validOccurrence before u of
    False => Left (ErrInvalidBefore u)
    True => case elem key seenIn of
      True => Left (ErrDuplicateOrigin u)
      False => case c == u of
        False => Left (ErrOriginMismatch u c)
        True => case applyFateE getOrig rebind before after x fate seenOut of
          Left err => Left err
          Right (mapped, seenOut') =>
            case transportEntriesGo getOrig rebind before after (key :: seenIn) seenOut' xs fs of
              Left err => Left err
              Right rest => Right (mapped ++ rest)

public export
transportWith : (a -> OccurrenceOrigin) -> (OccurrenceKind -> a -> a) ->
                (before, after : FnGraph) -> List a -> List (OccurrenceOrigin, UseFate) ->
                Either TransportError (List a)
transportWith origin rebind before after uses fates =
  case before.fnId == after.fnId of
    False => Left (ErrWrongFn before.fnId after.fnId)
    True => transportEntriesGo origin rebind before after [] [] uses fates

rebindSite : OccurrenceKind -> OccurrenceOrigin -> OccurrenceOrigin
rebindSite k o = { occKind := k } o

||| Check and transport raw `OccurrenceOrigin`s across one changed function body
||| in strict source order (first failure reported first).
public export
transportBodyUses : (before, after : FnGraph) -> List OccurrenceOrigin ->
                    List (OccurrenceOrigin, UseFate) -> Either TransportError (List OccurrenceOrigin)
transportBodyUses before after usesBefore fates = transportWith id rebindSite before after usesBefore fates

0 allAppend : {0 p : a -> Bool} -> (xs, ys : List a) ->
              all p xs = True -> all p ys = True -> all p (xs ++ ys) = True
allAppend [] _ _ py = py
allAppend (x :: xs) ys px py with (p x) proof hx
  _ | True  = allAppend xs ys px py
  _ | False = absurd px

0 applyClonesEValid : (getOrig : a -> OccurrenceOrigin) -> (rebind : OccurrenceKind -> a -> a) ->
                      (after : FnGraph) -> (x : a) -> (localSeen : List OccurrenceKind) ->
                      (seenOut : List OriginSiteKey) -> (ks : List OccurrenceKind) ->
                      (out : List a) -> (seenOut' : List OriginSiteKey) ->
                      applyClonesE getOrig rebind after x localSeen seenOut ks = Right (out, seenOut') ->
                      all (validOccurrence after . getOrig) out = True
applyClonesEValid _ _ _ _ _ _ [] _ _ Refl = Refl
applyClonesEValid getOrig rebind after x localSeen seenOut (k :: ks) out seenOut' eq
    with (elem k localSeen)
  _ | True = absurd eq
  _ | False with (validOccurrence after (getOrig (rebind k x))) proof hv
    _ | False = absurd eq
    _ | True with (elem (originSiteKey (getOrig (rebind k x))) seenOut)
      _ | True = absurd eq
      _ | False with (applyClonesE getOrig rebind after x (k :: localSeen) (originSiteKey (getOrig (rebind k x)) :: seenOut) ks) proof hr
        _ | Left _ = absurd eq
        _ | Right (rest, s') = case eq of
            Refl => rewrite hv in applyClonesEValid getOrig rebind after x (k :: localSeen)
                                    (originSiteKey (getOrig (rebind k x)) :: seenOut) ks rest s' hr

0 validConjunct : (x, y : Bool) -> (x && y) = True -> y = True
validConjunct False _ Refl impossible
validConjunct True _ eq = eq

0 applyFateEValid : (getOrig : a -> OccurrenceOrigin) -> (rebind : OccurrenceKind -> a -> a) ->
                    (before, after : FnGraph) -> (x : a) -> (fate : UseFate) ->
                    (seenOut : List OriginSiteKey) -> (out : List a) -> (seenOut' : List OriginSiteKey) ->
                    applyFateE getOrig rebind before after x fate seenOut = Right (out, seenOut') ->
                    all (validOccurrence after . getOrig) out = True
applyFateEValid getOrig _ before after x UseSurvived seenOut out seenOut' eq
    with (sitePreserved before after (getOrig x).occKind && validOccurrence after (getOrig x)) proof hok
  _ | False = absurd eq
  _ | True with (elem (originSiteKey (getOrig x)) seenOut)
    _ | True = absurd eq
    _ | False = case eq of
        Refl => rewrite validConjunct (sitePreserved before after (getOrig x).occKind) (validOccurrence after (getOrig x)) hok in Refl
applyFateEValid getOrig rebind before after x (UseReplaced k') seenOut out seenOut' eq
    with (k' == (getOrig x).occKind && sitePreserved before after (getOrig x).occKind)
  _ | True = absurd eq
  _ | False with (validOccurrence after (getOrig (rebind k' x))) proof hv
    _ | False = absurd eq
    _ | True with (elem (originSiteKey (getOrig (rebind k' x))) seenOut)
      _ | True = absurd eq
      _ | False = case eq of
          Refl => rewrite hv in Refl
applyFateEValid getOrig _ _ after x UseEliminated seenOut out seenOut' eq
    with (not (validOccurrence after (getOrig x)) && not (operandReferenced after (occOperand (getOrig x))))
  _ | False = absurd eq
  _ | True = case eq of
      Refl => Refl
applyFateEValid getOrig rebind _ after x (UseCloned k1 k2 ks) seenOut out seenOut' eq =
  applyClonesEValid getOrig rebind after x [] seenOut (k1 :: k2 :: ks) out seenOut' eq

0 transportEntriesValid : (getOrig : a -> OccurrenceOrigin) -> (rebind : OccurrenceKind -> a -> a) ->
                          (before, after : FnGraph) ->
                          (seenIn, seenOut : List OriginSiteKey) ->
                          (xs : List a) -> (fs : List (OccurrenceOrigin, UseFate)) ->
                          (out : List a) ->
                          transportEntriesGo getOrig rebind before after seenIn seenOut xs fs = Right out ->
                          all (validOccurrence after . getOrig) out = True
transportEntriesValid _ _ _ _ _ _ [] [] _ Refl = Refl
transportEntriesValid _ _ _ _ _ _ (_ :: _) [] _ eq = absurd eq
transportEntriesValid _ _ _ _ _ _ [] ((_, _) :: _) _ eq = absurd eq
transportEntriesValid getOrig rebind before after seenIn seenOut (x :: xs) ((c, fate) :: fs) out eq
    with (validOccurrence before (getOrig x))
  _ | False = absurd eq
  _ | True with (elem (originSiteKey (getOrig x)) seenIn)
    _ | True = absurd eq
    _ | False with (c == getOrig x)
      _ | False = absurd eq
      _ | True with (applyFateE getOrig rebind before after x fate seenOut) proof hm
        _ | Left _ = absurd eq
        _ | Right (mapped, seenOut') with (transportEntriesGo getOrig rebind before after (originSiteKey (getOrig x) :: seenIn) seenOut' xs fs) proof hr
          _ | Left _ = absurd eq
          _ | Right rest = case eq of
              Refl => allAppend mapped rest
                        (applyFateEValid getOrig rebind before after x fate seenOut mapped seenOut' hm)
                        (transportEntriesValid getOrig rebind before after (originSiteKey (getOrig x) :: seenIn) seenOut' xs fs rest hr)

export
0 transportBodyUsesValid : (before, after : FnGraph) ->
                         (usesBefore : List OccurrenceOrigin) ->
                         (fates : List (OccurrenceOrigin, UseFate)) ->
                         (usesAfter : List OccurrenceOrigin) ->
                         transportBodyUses before after usesBefore fates = Right usesAfter ->
                         all (validOccurrence after) usesAfter = True
transportBodyUsesValid before after usesBefore fates usesAfter eq with (before.fnId == after.fnId)
  _ | False = absurd eq
  _ | True  = transportEntriesValid id rebindSite before after [] [] usesBefore fates usesAfter eq

public export
substituteFates : (a -> OccurrenceOrigin) -> (oldKind, newKind : OccurrenceKind) ->
                  List a -> List (OccurrenceOrigin, UseFate)
substituteFates getOrig oldKind newKind =
  map (\x => let o = getOrig x in (o, if o.occKind == oldKind then UseReplaced newKind else UseSurvived))

public export
cloneFates : (a -> OccurrenceOrigin) -> (srcKind, k1, k2 : OccurrenceKind) -> List OccurrenceKind ->
             List a -> List (OccurrenceOrigin, UseFate)
cloneFates getOrig srcKind k1 k2 ks =
  map (\x => let o = getOrig x in (o, if o.occKind == srcKind then UseCloned k1 k2 ks else UseSurvived))
