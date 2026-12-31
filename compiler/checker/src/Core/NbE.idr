-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
module Core.NbE

import Core.Core
import Core.TT.Binder
import Data.IORef
import Data.Maybe
import Data.Vect

%default total

||| The evaluator's monad. A run branches on no error: the first read that
||| fails (a definition's row its file cannot give) is kept in the run's cell,
||| the run goes on with the answer given in its place, and `liftNbE` throws
||| what the cell holds, so no caller sees a value made of such an answer.
export
record NbE t where
  constructor MkNbE
  runNbE : IORef (Maybe Error) -> PrimIO t

-- Sequence two PrimIO actions through io_bind so stock Idris / Chez never
-- erases a matched world token and CSE-hoists the continuation.
%inline
seqNbE : PrimIO a -> (a -> PrimIO b) -> PrimIO b
seqNbE act k = toPrim (io_bind (fromPrim act) (\x => fromPrim (k x)))

export %inline
liftPrim : PrimIO a -> NbE a
liftPrim act = MkNbE (\_ => act)

export %inline
liftIO : IO a -> NbE a
liftIO op = liftPrim (toPrim op)

||| Runs a reader that may fail, going on with `answer` where it does.
export
orFail : (answer : a) -> Core a -> NbE a
orFail answer act = MkNbE (\failed => toPrim (coreRun act
  (\err => do modifyIORef failed (Just . fromMaybe err)
              pure answer)
  pure))

||| Keeps a value past the run, unless a read of the run failed: the value
||| may then be made of the answer given in the read's place.
export
unlessFailed : IO () -> NbE ()
unlessFailed keep = MkNbE (\failed => toPrim (do
  Nothing <- readIORef failed | Just _ => pure ()
  keep))

export %inline
liftNbE : NbE a -> Core a
liftNbE act = coreResult (toPrim (do
  failed <- newIORef Nothing
  x <- fromPrim (runNbE act failed)
  maybe (Right x) Left <$> readIORef failed))

-- Specialised Functor / Applicative / Monad (zero dictionary passing).
export %inline
pure : a -> NbE a
pure x = MkNbE (\_, w => MkIORes x w)

export %inline
map : (a -> b) -> NbE a -> NbE b
map f a = MkNbE (\failed => seqNbE (runNbE a failed) (\x, w => MkIORes (f x) w))

export %inline
(<$>) : (a -> b) -> NbE a -> NbE b
(<$>) = map

export %inline
(<*>) : NbE (a -> b) -> NbE a -> NbE b
f <*> a = MkNbE (\failed => seqNbE (runNbE f failed)
                 (\g => seqNbE (runNbE a failed) (\x, w => MkIORes (g x) w)))

export %inline
(>>=) : NbE a -> (a -> NbE b) -> NbE b
act >>= f = MkNbE (\failed => seqNbE (runNbE act failed) (\x => runNbE (f x) failed))

export %inline
(>>) : NbE () -> Lazy (NbE b) -> NbE b
act >> next = act >>= \_ => next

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
