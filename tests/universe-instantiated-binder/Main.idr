-- expect-stdout: 0\n42\n(20, "ab")\n4\n4\n7\n7\n
module Main

import Prelude
import Data.IORef

-- A type parameter given a universe makes a later binder of that type a
-- type: `x : a` at `a = Type`; given an interface's type, an
-- implementation. The checker's context references are the first shape:
-- `Ref` is indexed by a label whose type is a parameter, a `Type` at every
-- use, so each label is a type that keys `get`, `put` and `update`, read
-- and written in a world-passing monad, `put` reached only through
-- `update`.

record Core t where
  constructor MkCore
  runCore : PrimIO (Either String t)

coreLift : IO a -> Core a
coreLift op = MkCore (\w => case toPrim op w of
                              MkIORes a w' => MkIORes (Right a) w')

(>>=) : Core a -> (a -> Core b) -> Core b
(>>=) (MkCore act) f
    = MkCore (toPrim (io_bind (fromPrim act) (\r => fromPrim (case r of
                                                                 Left e => \w => MkIORes (Left e) w
                                                                 Right v => runCore (f v)))))

(>>) : Core () -> Core a -> Core a
ma >> mb = ma >>= const mb

coreRun : Core a -> (String -> IO b) -> (a -> IO b) -> IO b
coreRun (MkCore act) err ok = fromPrim (toPrim (io_bind (fromPrim act) (either err ok)))

data Ref : (l : label) -> Type -> Type where
  [search l]
  MkRef : IORef a -> Ref x a

get : (0 x : label) -> {auto ref : Ref x a} -> Core a
get x {ref = MkRef io} = coreLift (readIORef io)

put : (0 x : label) -> {auto ref : Ref x a} -> a -> Core ()
put x {ref = MkRef io} val = coreLift (writeIORef io val)

update : (0 x : label) -> {auto ref : Ref x a} -> (a -> a) -> Core ()
update x f = do v <- get x
                put x (f v)

data Ctxt : Type where
data Name : Type where

-- The same shape with no reference: `x` is a type where `a` is `Type`, an
-- erased number where `a` is `Nat`, a type taken at quantity many, and an
-- implementation where `a` is `Show Int`.
count : {a : Type} -> (0 x : a) -> Nat -> Nat
count x n = S n

via : {a : Type} -> (0 x : a) -> Nat
via x = count x 3

pick : {a : Type} -> a -> Nat -> Nat
pick x n = n + 2

held : {a : Type} -> a -> Nat
held x = pick x 5

-- The same result family crosses the Either field inside a stored action.
data World = Loaded Int

Reload : Maybe Int -> Type
Reload Nothing = ()
Reload (Just _) = World

load : (k : Maybe Int) -> Core (Reload k)
load Nothing = coreLift (pure ())
load (Just n) = coreLift (pure (Loaded n))

value : (k : Maybe Int) -> Reload k -> Int
value Nothing () = 0
value (Just _) (Loaded n) = n

check : Maybe Int -> IO ()
check k = coreRun (load k) putStrLn (printLn . value k)

main : IO ()
main = do
  check Nothing
  check (Just 42)
  counter <- newIORef (the Int 1)
  name <- newIORef "a"
  let c = MkRef {x = Ctxt} counter
  let n = MkRef {x = Name} name
  coreRun (do update Ctxt (+ 1)
              update Name (++ "b")
              update Ctxt (* 10)
              v <- get Ctxt
              s <- get Name
              coreLift (pure (v, s)))
          putStrLn printLn
  printLn (via {a = Type} Int)
  printLn (via {a = Nat} 4)
  printLn (held {a = Type} String)
  printLn (held {a = Show Int} %search)
