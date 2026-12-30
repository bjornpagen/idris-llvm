-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scoped hash-consing and allocation of nodes and regions.
module UOp.Arena.Builder

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import public UOp.Arena.Graph
import UOp.Bits
import UOp.Literal
import UOp.Op
import UOp.Types

%default total

-- Typed scoped hash-consing table (zero String keys, exact IEEE-754 float bits)

public export
data PureKey : Type where
  PKConst      : ConstVal -> PureKey
  PKAlu        : (op : AluOp) -> Ty -> (xs : List UOpId) ->
                 {auto 0 size : aluArity op = length xs} -> PureKey
  PKCast       : (op : CastOp) -> (ty : Ty) -> UOpId ->
                 {auto 0 scalar : scalarCast op ty = True} -> PureKey
  PKWhere      : (ty : Ty) -> UOpId -> UOpId -> UOpId ->
                 {auto 0 scalar : isManagedTy ty = False} -> PureKey

public export
Eq PureKey where
  PKConst a == PKConst b = a == b
  PKAlu o1 t1 s1 == PKAlu o2 t2 s2 = o1 == o2 && t1 == t2 && s1 == s2
  PKCast c1 t1 u1 == PKCast c2 t2 u2 = c1 == c2 && t1 == t2 && u1 == u2
  PKWhere t1 c1 a1 b1 == PKWhere t2 c2 a2 b2 = t1 == t2 && c1 == c2 && a1 == a2 && b1 == b2
  _ == _ = False

export cmpTy : Ty -> Ty -> Ordering
cmpTyList : List Ty -> List Ty -> Ordering

cmpTy (TInt w1 s1)    (TInt w2 s2)    = compare (widthCode w1) (widthCode w2) <+> compare (signedCode s1) (signedCode s2)
cmpTy (TSum x)        (TSum y)        = compare x y
cmpTy (TProd xs)      (TProd ys)      = cmpTyList xs ys
cmpTy (TArray r1 t1)  (TArray r2 t2)  = compare r1 r2 <+> cmpTy t1 t2
cmpTy (TLArray r1 t1) (TLArray r2 t2) = compare r1 r2 <+> cmpTy t1 t2
cmpTy (TIORef t1)     (TIORef t2)     = cmpTy t1 t2
cmpTy (TIOArray t1)   (TIOArray t2)   = cmpTy t1 t2
cmpTy (TClosure x)    (TClosure y)    = compare x y
cmpTy (TMemo t1)      (TMemo t2)      = cmpTy t1 t2
cmpTy (THolePtr t1)   (THolePtr t2)   = cmpTy t1 t2
cmpTy (TPacked4 p1)   (TPacked4 p2)   = compare (packed4Code p1) (packed4Code p2)
cmpTy (TVec n1 t1)    (TVec n2 t2)    = compare n1 n2 <+> cmpTy t1 t2
cmpTy (TFin b1)       (TFin b2)       = compare b1 b2
cmpTy a               b               = compare (tyTag a) (tyTag b)

cmpTyList []        []        = EQ
cmpTyList []        (_ :: _)  = LT
cmpTyList (_ :: _)  []        = GT
cmpTyList (x :: xs) (y :: ys) = cmpTy x y <+> cmpTyList xs ys

cmpAluOp : AluOp -> AluOp -> Ordering
cmpAluOp (AluLop3 x) (AluLop3 y) = compare x y
cmpAluOp a b = compare (aluOpCode a) (aluOpCode b)

pureKeyTag : PureKey -> Bits8
pureKeyTag (PKConst _)       = 0
pureKeyTag (PKAlu _ _ _)     = 1
pureKeyTag (PKCast _ _ _)    = 2
pureKeyTag (PKWhere _ _ _ _) = 3

public export
Ord PureKey where
  compare a b = case compare (pureKeyTag a) (pureKeyTag b) of
    EQ => case (a, b) of
      (PKConst x, PKConst y) => compare x y
      (PKAlu o1 t1 s1, PKAlu o2 t2 s2) => cmpAluOp o1 o2 <+> cmpTy t1 t2 <+> compare s1 s2
      (PKCast c1 t1 u1, PKCast c2 t2 u2) => compare (castOpCode c1) (castOpCode c2) <+> cmpTy t1 t2 <+> compare u1 u2
      (PKWhere t1 c1 a1 b1, PKWhere t2 c2 a2 b2) => cmpTy t1 t2 <+> compare c1 c2 <+> compare a1 a2 <+> compare b1 b2
      _ => EQ
    ord => ord

public export
recipeNode : UOpId -> RegionId -> PureKey -> UOpNode
recipeNode u r (PKConst c) = allocatedNode u (constTy c) r [] (InstConst c)
recipeNode u r (PKAlu op t xs {size}) = allocatedNode u t r xs (InstAlu op) {arity = size}
recipeNode u r (PKCast op t x) = allocatedNode u t r [x] (InstCast op)
recipeNode u r (PKWhere t c a b) = allocatedNode u t r [c,a,b] InstWhere

||| The region of a function body is the first to be numbered.
public export
rootId : RegionId
rootId = fst (allot emptyBound)
