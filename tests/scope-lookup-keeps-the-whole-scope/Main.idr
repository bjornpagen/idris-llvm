-- expect-stdout: 8\n
-- The growth walk's scope lookup (Growth.Sites.partAt): a variable's entry
-- is found in the layer that binds it and moved past the layers inside it
-- at once. The walk down the layers keeps the whole scope `full` fixed in
-- its type and carries what lies inside as a size, with an erased equation
-- `full = inner ++ vs`, so no recursion's type grows a layer a call: the
-- growth check admits it. Written with the result typed `f (inner ++ vs)`
-- and the size growing at each call, the same walk passes `ns` through the
-- type-level `(++)` to the lookup at its bottom, which nothing bounds, and
-- growth refuses it. The families an entry part selects include one a
-- type function computes (`KnownType`), as the walk's own do.
module Main

import Prelude
import Data.List

%default total

-- A variable of a scope, by its index.
data IsVar : String -> Nat -> List String -> Type where
  First : IsVar n Z (n :: ns)
  Later : IsVar n i ns -> IsVar n (S i) (m :: ns)

-- A scope's size.
record SizeOf (xs : List String) where
  constructor MkSizeOf
  size : Nat

zero : SizeOf []
zero = MkSizeOf 0

plusSize : SizeOf xs -> SizeOf ys -> SizeOf (xs ++ ys)
plusSize (MkSizeOf a) (MkSizeOf b) = MkSizeOf (a + b)

sizeOfList : (xs : List String) -> SizeOf xs
sizeOfList xs = MkSizeOf (length xs)

-- A term over a scope.
data T : List String -> Type where
  V : Nat -> T vs
  App : T vs -> T vs -> T vs

weakenT : SizeOf inner -> T vs -> T (inner ++ vs)
weakenT (MkSizeOf k) (V i) = V (i + k)
weakenT s (App f a) = App (weakenT s f) (weakenT s a)

-- One entry per variable.
data ByVar : List String -> Type -> Type where
  Nil : ByVar [] a
  (::) : a -> ByVar vs a -> ByVar (v :: vs) a

lookupVar : (idx : Nat) -> (_ : IsVar n idx vs) -> ByVar vs a -> a
lookupVar Z First (x :: _) = x
lookupVar (S i) (Later p) (_ :: xs) = lookupVar i p xs

-- What a variable stands for, and its type.
record Standing (vs : List String) where
  constructor MkStanding
  stand : T vs
  type : Maybe (T vs)

KnownType : List String -> Type
KnownType vs = Maybe (T vs)

data EntryPart : (List String -> Type) -> Type where
  WholeEntry : EntryPart Standing
  StandOnly : EntryPart T
  TypeOnly : EntryPart KnownType

partOf : EntryPart f -> Standing vs -> f vs
partOf WholeEntry e = e
partOf StandOnly e = e.stand
partOf TypeOnly e = e.type

moveStanding : SizeOf inner -> Standing vs -> Standing (inner ++ vs)
moveStanding s (MkStanding t ty) = MkStanding (weakenT s t) (weakenT s <$> ty)

movePart : EntryPart f -> SizeOf inner -> f vs -> f (inner ++ vs)
movePart WholeEntry s e = moveStanding s e
movePart StandOnly s t = weakenT s t
movePart TypeOnly s ty = weakenT s <$> ty

-- Where a variable lies: in the first `k` of a scope, or past them.
locate : (ns : List String) -> (idx : Nat) -> (_ : IsVar n idx (ns ++ vs)) ->
         Either (i : Nat ** IsVar n i ns) (i : Nat ** IsVar n i vs)
locate [] idx p = Right (idx ** p)
locate (m :: ms) Z First = Left (Z ** First)
locate (m :: ms) (S i) (Later p) = case locate ms i p of
  Left (j ** q) => Left (S j ** Later q)
  Right r => Right r

data Env : List String -> Type where
  Flat : ByVar vs (Standing vs) -> Env vs
  Layer : {ns : List String} -> ByVar ns (Standing (ns ++ vs)) -> Env vs -> Env (ns ++ vs)

inLayers : EntryPart f -> SizeOf inner -> (0 _ : full = inner ++ vs) -> (idx : Nat) -> (_ : IsVar n idx vs) -> Env vs -> f full
inLayers k past same idx p (Flat es) = replace {p = f} (sym same) (movePart k past (partOf k (lookupVar idx p es)))
inLayers {inner} k past same idx p (Layer {ns} {vs = outer} es rest) = case locate ns idx p of
  Left (i ** q) => replace {p = f} (sym same) (movePart k past (partOf k (lookupVar i q es)))
  Right (i ** q) => inLayers k (plusSize past (sizeOfList ns)) (trans same (appendAssociative inner ns outer)) i q rest

partAt : EntryPart f -> (idx : Nat) -> (_ : IsVar n idx vs) -> Env vs -> f vs
partAt k idx p env = inLayers k zero Refl idx p env

env3 : Env ["c", "b", "a"]
env3 = Layer {ns = ["c"]} [MkStanding (V 0) Nothing] (Layer {ns = ["b"]} [MkStanding (V 1) Nothing] (Flat [MkStanding (App (V 0) (V 0)) (Just (V 0))]))

size : T vs -> Nat
size (V i) = i
size (App f a) = size f + size a

main : IO ()
main = do
  let s = partAt StandOnly 2 (Later (Later First)) env3
  let e = partAt WholeEntry 1 (Later First) env3
  let t = partAt TypeOnly 2 (Later (Later First)) env3
  printLn (size s + size e.stand + maybe 0 size t)
