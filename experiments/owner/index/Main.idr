module Main
import System
import Original
import Edited

%default total

main : IO ()
main = do
 let a = Original.observations
 let b = Edited.observations
 traverse_ (\p => putStrLn (fst p ++ " " ++ show (snd p))) a
 traverse_ (\p => putStrLn (fst p ++ " " ++ show (snd p))) b
 if a == b && length a == 16 && all snd b then pure () else die "witness mismatch"
