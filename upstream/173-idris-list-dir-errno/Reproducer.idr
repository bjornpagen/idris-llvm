-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| upstream/173-idris-list-dir-errno's reproducer: a directory read to its
||| end by `nextDirEntry` in a `HasIO` whose lift makes a call that fails
||| before each primitive it lifts, as a lift that logs or traces may. The
||| pinned base reads `errno` in a lift of its own after the one that read
||| the entry, so it reads that call's failure and reports the end of the
||| directory as a failed listing. Patched, the call that reads the entry
||| records why it read none, and the end is the end.
module Main

import System
import System.Directory
import System.File

record Noisy a where
  constructor MkNoisy
  unNoisy : IO a

Functor Noisy where
  map f (MkNoisy act) = MkNoisy (map f act)

Applicative Noisy where
  pure x = MkNoisy (pure x)
  MkNoisy f <*> MkNoisy x = MkNoisy (f <*> x)

Monad Noisy where
  MkNoisy act >>= k = MkNoisy (act >>= unNoisy . k)

-- Each lifted action runs after an open that fails (ENOENT), which leaves
-- errno set.
HasIO Noisy where
  liftIO act = MkNoisy (ignore (openFile "/nonexistent/upstream-173" Read) >> act)

-- The entries of `d` left, counted on `n`.
entries : Directory -> Nat -> Noisy (Either FileError Nat)
entries d n = do
  Right (Just _) <- nextDirEntry d
    | Right Nothing => pure (Right n)
    | Left e => pure (Left e)
  entries d (S n)

main : IO ()
main = do
  [_, dir] <- getArgs
    | _ => putStrLn "usage: reproducer DIR"
  Right d <- openDir dir
    | Left e => putStrLn (dir ++ ": " ++ show e)
  listed <- unNoisy (entries d Z)
  closeDir d
  case listed of
    Right n => putStrLn ("listed " ++ show n ++ " entries")
    Left e => putStrLn ("listing failed at its end: " ++ show e)
