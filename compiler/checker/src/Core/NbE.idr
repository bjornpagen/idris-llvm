-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
module Core.NbE

import Core.Core
import Core.TT.Binder
import Data.Vect

%default total

||| Infallible inner NbE monad: a linear world function with zero error sum
||| allocation or per-bind branching and zero ambient context reference loads.
public export
record NbE t where
  constructor MkNbE
  runNbE : PrimIO t

-- Sequence two PrimIO actions through io_bind so stock Idris / Chez never
-- erases a matched world token and CSE-hoists the continuation.
%inline
seqNbE : PrimIO a -> (a -> PrimIO b) -> PrimIO b
seqNbE act k = toPrim (io_bind (fromPrim act) (\x => fromPrim (k x)))

export %inline
liftPrim : PrimIO a -> NbE a
liftPrim = MkNbE

export %inline
liftIO : IO a -> NbE a
liftIO op = MkNbE (toPrim op)

export %inline
liftNbE : NbE a -> Core a
liftNbE act = coreLift (fromPrim (runNbE act))

-- Specialised Functor / Applicative / Monad (zero dictionary passing).
export %inline
pure : a -> NbE a
pure x = MkNbE (\w => MkIORes x w)

export %inline
map : (a -> b) -> NbE a -> NbE b
map f a = MkNbE (seqNbE (runNbE a) (\x, w => MkIORes (f x) w))

export %inline
(<$>) : (a -> b) -> NbE a -> NbE b
(<$>) = map

export %inline
(<*>) : NbE (a -> b) -> NbE a -> NbE b
f <*> a = MkNbE (seqNbE (runNbE f) (\g => seqNbE (runNbE a) (\x, w => MkIORes (g x) w)))

export %inline
(>>=) : NbE a -> (a -> NbE b) -> NbE b
act >>= f = MkNbE (seqNbE (runNbE act) (\x => runNbE (f x)))

traverse' : (a -> NbE b) -> List a -> List b -> NbE (List b)
traverse' _ [] acc = pure (reverse acc)
traverse' f (x :: xs) acc = traverse' f xs (!(f x) :: acc)

export %inline
traverse : (a -> NbE b) -> List a -> NbE (List b)
traverse f xs = traverse' f xs []

export
traverseVect : (a -> NbE b) -> Vect n a -> NbE (Vect n b)
traverseVect _ [] = pure []
traverseVect f (x :: xs) = (::) <$> f x <*> traverseVect f xs

namespace PiInfo
  export
  traverse : (a -> NbE b) -> PiInfo a -> NbE (PiInfo b)
  traverse _ Explicit = pure Explicit
  traverse _ Implicit = pure Implicit
  traverse _ AutoImplicit = pure AutoImplicit
  traverse f (DefImplicit t) = DefImplicit <$> f t

namespace Binder
  export
  traverse : (a -> NbE b) -> Binder a -> NbE (Binder b)
  traverse f (Lam fc c p ty) = Lam fc c <$> traverse f p <*> f ty
  traverse f (Let fc c val ty) = Let fc c <$> f val <*> f ty
  traverse f (Pi fc c p ty) = Pi fc c <$> traverse f p <*> f ty
  traverse f (PVar fc c p ty) = PVar fc c <$> traverse f p <*> f ty
  traverse f (PLet fc c val ty) = PLet fc c <$> f val <*> f ty
  traverse f (PVTy fc c ty) = PVTy fc c <$> f ty

namespace Functor
  export
  [NBE] Functor NbE where
    map = Core.NbE.map

namespace Applicative
  export
  [NBE] Applicative NbE using Functor.NBE where
    pure = Core.NbE.pure
    (<*>) = Core.NbE.(<*>)
