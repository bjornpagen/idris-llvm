-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closure identities, lexical arguments and checked worker reservation.
module Front.Builder.Signature

import Core.Case.CaseTree
import Core.Context
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.HasLength
import Data.Maybe
import Data.Nat
import Data.String
import Decidable.Equality
import Front.Lower.Env
import Idris.Snapshot
import Libraries.Data.List.SizeOf
import Linear.String.Iterator as StrIter
import Data.SortedMap
import Libraries.Data.IntMap
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Types

%default total

||| Each application consumes one source argument. Only a runtime
||| binder contributes an operand to the closure calling convention.
public export
data ClosBinder = ErasedBinder | RuntimeBinder Ty OwnershipMode

public export
Eq ClosBinder where
  ErasedBinder == ErasedBinder = True
  RuntimeBinder t m == RuntimeBinder u n = t == u && m == n
  _ == _ = False

public export
decEqClosBinder : (a, b : ClosBinder) -> Dec (a = b)
decEqClosBinder ErasedBinder ErasedBinder = Yes Refl
decEqClosBinder (RuntimeBinder t m) (RuntimeBinder u n) = case (decEqTy t u, decEq m n) of
  (Yes Refl, Yes Refl) => Yes Refl
  (No neq, _)          => No (\case Refl => neq Refl)
  (_, No neq)          => No (\case Refl => neq Refl)
decEqClosBinder ErasedBinder (RuntimeBinder {}) = No (\Refl impossible)
decEqClosBinder (RuntimeBinder {}) ErasedBinder = No (\Refl impossible)

Ord ClosBinder where
  compare ErasedBinder ErasedBinder = EQ
  compare ErasedBinder (RuntimeBinder {}) = LT
  compare (RuntimeBinder {}) ErasedBinder = GT
  compare (RuntimeBinder t m) (RuntimeBinder u n) = cmpTy t u <+> compare (ownershipCode m) (ownershipCode n)

record ClosSigKey where
  constructor MkClosSigKey
  sigBinder : ClosBinder
  sigRet    : Ty

Eq ClosSigKey where
  a == b = a.sigBinder == b.sigBinder && a.sigRet == b.sigRet

Ord ClosSigKey where
  compare a b = compare a.sigBinder b.sigBinder <+> cmpTy a.sigRet b.sigRet

||| Only the registry can pair a family ID with its signature.
export
data ClosHandle : Type where
  MkClosHandle : Nat -> ClosSigKey -> ClosHandle

export
(.closId) : ClosHandle -> Nat
(.closId) (MkClosHandle cid _) = cid

export
(.closBinder) : ClosHandle -> ClosBinder
(.closBinder) (MkClosHandle _ k) = k.sigBinder

export
(.argParams) : ClosHandle -> List (Ty, OwnershipMode)
(.argParams) h = case h.closBinder of
  ErasedBinder => []
  RuntimeBinder t m => [(t, m)]

export
(.retTy) : ClosHandle -> Ty
(.retTy) (MkClosHandle _ k) = k.sigRet

export
Eq ClosHandle where
  MkClosHandle i a == MkClosHandle j b = i == j && a == b

||| Sealed bidirectional closure-family registry guaranteeing every `ClosHandle`
||| corresponds to a unique registered `(argParams, retTy)` signature.
export
record ClosTable where
  constructor MkClosTable
  nextClos  : Nat
  closIdMap : SortedMap ClosSigKey ClosHandle
  closSigs  : IntMap ClosHandle

export
emptyClosTable : ClosTable
emptyClosTable = MkClosTable 0 SortedMap.empty IntMap.empty

export
mintClosHandle : ClosBinder -> Ty -> ClosTable -> (ClosHandle, ClosTable)
mintClosHandle arg retTy tbl =
  let key = MkClosSigKey arg retTy in
  case SortedMap.lookup key tbl.closIdMap of
    Just h  => (h, tbl)
    Nothing =>
      let h = MkClosHandle tbl.nextClos key
      in (h, { nextClos  := S h.closId
             , closIdMap $= SortedMap.insert key h
             , closSigs  $= IntMap.insert (cast h.closId) h } tbl)

export
lookupClosHandle : Nat -> ClosTable -> Maybe ClosHandle
lookupClosHandle cid tbl = IntMap.lookup (cast cid) tbl.closSigs

||| Emit each registered family once, in ascending family ID order.
export
closureSignatures : ClosTable -> Maybe ClosEnv
closureSignatures tbl = collect 0 (IntMap.values tbl.closSigs) []
  where
    collect : Nat -> List ClosHandle -> ClosEnv -> Maybe ClosEnv
    collect next [] acc = if next == tbl.nextClos then Just (reverse acc) else Nothing
    collect next (h :: hs) acc =
      if h.closId == next
         then collect (S next) hs (MkClosSig h.argParams h.retTy :: acc)
         else Nothing

public export
record FnInfo where
  constructor MkFnInfo
  fnId        : FnId
  mangledName : String
  paramTys    : List (Ty, OwnershipMode)
  retTy       : Ty

public export
decEqFnInfo : (a, b : FnInfo) -> Dec (a = b)
decEqFnInfo (MkFnInfo i1 n1 p1 r1) (MkFnInfo i2 n2 p2 r2) =
  case (decEq i1 i2, decEq n1 n2, decEqParamList p1 p2, decEqTy r1 r2) of
    (Yes Refl, Yes Refl, Yes Refl, Yes Refl) => Yes Refl
    (No neq, _, _, _) => No (\eq => neq (cong (.fnId) eq))
    (_, No neq, _, _) => No (\eq => neq (cong (.mangledName) eq))
    (_, _, No neq, _) => No (\eq => neq (cong (.paramTys) eq))
    (_, _, _, No neq) => No (\eq => neq (cong (.retTy) eq))

||| Decide a Boolean predicate into an erased equality proof when true.
export
checkTrue : (b : Bool) -> Maybe (b = True)
checkTrue False = Nothing
checkTrue True  = Just Refl

mutual
  public export
  smallerTree : Thin xs ys -> CaseTree ys -> Maybe (CaseTree xs)
  smallerTree th (Case {name} _ p ty alts) = do
    MkNVar slot <- shrinkVar th p
    pure (Case {name} _ slot !(shrink ty th) !(smallerAlts th alts))
  smallerTree th (STerm i t) = STerm i <$> shrink t th
  smallerTree _ Impossible = Just Impossible
  smallerTree _ Unmatched = Just Unmatched

  smallerAlts : Thin xs ys -> List (CaseAlt ys) -> Maybe (List (CaseAlt xs))
  smallerAlts _ [] = Just []
  smallerAlts th (a :: rest) = [| smallerAlt th a :: smallerAlts th rest |]

  smallerAlt : Thin xs ys -> CaseAlt ys -> Maybe (CaseAlt xs)
  smallerAlt th (ConCase n k args sc) = ConCase n k args <$> smallerTree (keeps args th) sc
  smallerAlt th (ConstCase c sc) = ConstCase c <$> smallerTree th sc
  smallerAlt th (DelayCase t a sc) = DelayCase t a <$> smallerTree (Keep (Keep th)) sc
  smallerAlt th (DefaultCase sc) = DefaultCase <$> smallerTree th sc

-- One binding plan supplies both the ABI and the lexical environment.
-- Unbound slots must have been removed by projection before binding.
public export
data ParamClass
  = PStatic ClosedTerm
  | PUnbound
  | PStaticCap ClosedTerm (List Ty)
  | PErased
  | PRuntime Ty OwnershipMode (Maybe ClosedTerm)

public export
runtimeParams : List ParamClass -> List (Ty, OwnershipMode)
runtimeParams = concatMap (\case PRuntime t m _ => [(t, m)]; PStaticCap _ ts => map (, Owned) ts; _ => [])

takeExact : (ts : List Ty) -> List UOpId -> Maybe (List (UOpId, Ty), List UOpId)
takeExact [] us = Just ([], us)
takeExact (t :: ts) (u :: us) = mapFst ((u, t) ::) <$> takeExact ts us
takeExact (_ :: _) [] = Nothing

public export
bindFormals : List ParamClass -> List UOpId -> Maybe (List LocalVal)
bindFormals [] [] = Just []
bindFormals (PRuntime ty _ Nothing :: bs) (u :: us) = (VRuntime u ty ::) <$> bindFormals bs us
bindFormals (PRuntime ty _ (Just sh) :: bs) (u :: us) = (VRefined u ty sh ::) <$> bindFormals bs us
bindFormals (PStatic tm :: bs) us = (VStatic tm ::) <$> bindFormals bs us
bindFormals (PStaticCap tm cs :: bs) us = do
  (pairs, rest) <- takeExact cs us
  (VStaticCap tm pairs ::) <$> bindFormals bs rest
bindFormals (PErased :: bs) us = (VErased ::) <$> bindFormals bs us
bindFormals _ _ = Nothing

||| Convert an erased-position mask and projected `(UOpId, Ty)` pairs into
||| exact `LocalVal` bindings (`Nothing` on length/mask mismatch).
public export
maskToLocalVals : List Bool -> List (UOpId, Ty) -> Maybe (List LocalVal)
maskToLocalVals [] [] = Just []
maskToLocalVals (True :: es) ps = (VErased ::) <$> maskToLocalVals es ps
maskToLocalVals (False :: es) ((u, t) :: ps) = (VRuntime u t ::) <$> maskToLocalVals es ps
maskToLocalVals _ _ = Nothing

hexDigit : Nat -> Char
hexDigit 0  = '0'
hexDigit 1  = '1'
hexDigit 2  = '2'
hexDigit 3  = '3'
hexDigit 4  = '4'
hexDigit 5  = '5'
hexDigit 6  = '6'
hexDigit 7  = '7'
hexDigit 8  = '8'
hexDigit 9  = '9'
hexDigit 10 = 'a'
hexDigit 11 = 'b'
hexDigit 12 = 'c'
hexDigit 13 = 'd'
hexDigit 14 = 'e'
hexDigit _  = 'f'

hexByte : Nat -> String
hexByte b = pack [hexDigit (divNatNZ b 16 ItIsSucc), hexDigit (modNatNZ b 16 ItIsSucc)]

hexCodePoint : Nat -> String
hexCodePoint n =
  if n < 0x80 then hexByte n
  else if n < 0x800 then
    hexByte (0xC0 + divNatNZ n 64 ItIsSucc) ++ hexByte (0x80 + modNatNZ n 64 ItIsSucc)
  else if n < 0x10000 then
    hexByte (0xE0 + divNatNZ n 4096 ItIsSucc)
      ++ hexByte (0x80 + modNatNZ (divNatNZ n 64 ItIsSucc) 64 ItIsSucc)
      ++ hexByte (0x80 + modNatNZ n 64 ItIsSucc)
  else
    hexByte (0xF0 + divNatNZ n 262144 ItIsSucc)
      ++ hexByte (0x80 + modNatNZ (divNatNZ n 4096 ItIsSucc) 64 ItIsSucc)
      ++ hexByte (0x80 + modNatNZ (divNatNZ n 64 ItIsSucc) 64 ItIsSucc)
      ++ hexByte (0x80 + modNatNZ n 64 ItIsSucc)

isMangleAlnum : Int -> Bool
isMangleAlnum o = (o >= 48 && o <= 57) || (o >= 65 && o <= 90) || (o >= 97 && o <= 122)

escapeMangleChar : Char -> String
escapeMangleChar '_'  = "__"
escapeMangleChar '.'  = "_x2e_"
escapeMangleChar '\'' = "_x27_"
escapeMangleChar c    = "_x" ++ hexCodePoint (cast {to = Nat} (ord c)) ++ "_"

mangleName : String -> String
mangleName s =
  let n : Int = prim__strLength s
  in if n <= 0 then "" else go (cast {to = Nat} n) 0 0 []
  where
    flush : Int -> Int -> List String -> List String
    flush start cur acc = if cur > start then prim__strSubstr start (cur - start) s :: acc else acc

    go : Nat -> Int -> Int -> List String -> String
    go Z start cur acc = case acc of
      [] => if start == 0 then s else ""
      _  => fastConcat (reverse (flush start cur acc))
    go (S rem) start cur acc =
      let c = StrIter.strCharAt s cur
      in if isMangleAlnum (ord c)
           then go rem start (cur + 1) acc
           else go rem (cur + 1) (cur + 1) (escapeMangleChar c :: flush start cur acc)

export
reserveWorker : {0 w : CheckedWorld} -> {0 gd : GlobalDef} ->
                (decl : Declaration w gd) -> (execIO : Bool) ->
                (ps : List ParamClass) -> (retTy : Ty) -> (start : Bound Functions) ->
                (FnInfo, Bound Functions)
reserveWorker decl execIO ps retTy start =
  let (fid, next) = allot start
      mangle = mangleName (show (declarationName decl))
      name = "idr_" ++ mangle ++ (if execIO then "__io" else "") ++ "__f" ++ show fid
  in (MkFnInfo fid name (runtimeParams ps) retTy, next)

||| Unwrap `let`/`plet` chains around an elaborator-inserted `Delay` (`ByElaborator`).
||| Explicit source `Delay` (`InSource`) keeps outer `let` bindings eager.
public export
unwrapDelayedLet : Term vars -> Maybe (Term vars)
unwrapDelayedLet (TDelay _ (MkDelaying _ ByElaborator) _ a) = Just a
unwrapDelayedLet (Bind bfc x b@(Let {}) sc)  = Bind bfc x b <$> unwrapDelayedLet sc
unwrapDelayedLet (Bind bfc x b@(PLet {}) sc) = Bind bfc x b <$> unwrapDelayedLet sc
unwrapDelayedLet _                           = Nothing
