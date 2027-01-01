-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2027 Bjorn Pagen
module Main

import Data.IORef

record Rule where
  constructor R
  checkByte : Int -> Bool
  accept : Int -> Int

bits : Int -> List Int
bits v = if v <= 0 then [] else v :: bits (v - 1)

rule : Int -> Rule
rule n = let choices = bits n in R (\x => elem x choices) (+ n)

alt : Rule -> Rule -> Rule
alt a b = R (\i => a.checkByte i || b.checkByte i)
            (\i => if a.checkByte i then a.accept i else b.accept i)

grammar : Rule
grammar = alt (rule 2) (alt (rule 4) (alt (rule 6) (alt (rule 8) (rule 10))))

loop : Int -> Int -> Int
loop n acc = if n == 0 then acc else loop (n - 1) (acc + grammar.accept n)

withState : IORef Int -> IO Rule
withState r = do
  v <- readIORef r
  writeIORef r (v + 1)
  pure (rule v)

runTwo : Rule -> Rule -> Int
runTwo a b = a.accept 1 * 100 + b.accept 1

main : IO ()
main = do
  c <- getChar
  let i = ord c - ord '0'
  ref <- newIORef i
  a <- withState ref
  b <- withState ref
  printLn (runTwo a b)
  printLn (loop i 0)
  printLn !(readIORef ref)
