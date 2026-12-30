-- expect-stdout: [1, 2, 3]\n
module Main

import Prelude

-- A traversal in IO whose results carry erased equality proofs in pairs,
-- each taken out of its pair and passed on. Its compiled root matches an
-- `Either` whose case jumps to the join point around the match, after
-- field reads nothing uses: once they are erased the match is still
-- live, since control leaves it by the jump, and the program prints the
-- list rather than reaching what follows the match.
record Sub (a : Type) (p : a -> Type) where
  constructor Element
  fst : a
  0 snd : p fst

Alike : (b -> c) -> (a -> c) -> List b -> List a -> Type
Alike p q ys xs = (k : Int) -> map p ys = map q xs

0 consAlike : {0 p : b -> c} -> {0 q : a -> c} -> p y = q x -> Alike p q ys xs -> Alike p q (y :: ys) (x :: xs)
consAlike same a k = rewrite same in rewrite a k in Refl

traverseAlike : Monad m => {0 p : b -> c} -> {0 q : a -> c} ->
                ((x : a) -> m (Either String (Sub b (\y => p y = q x)))) -> (xs : List a) ->
                m (Either String (Sub (List b) (\ys => Alike p q ys xs)))
traverseAlike f [] = pure (Right (Element [] (\k => Refl)))
traverseAlike f (x :: xs) = do
  Right (Element y same) <- f x
    | Left err => pure (Left err)
  Right (Element ys a) <- traverseAlike f xs
    | Left err => pure (Left err)
  pure (Right (Element (y :: ys) (consAlike same a)))

data Dec = MkDec Int

decOf : Int -> Dec
decOf n = MkDec n

record Entry where
  constructor MkEntry
  val : Int

entryDec : Entry -> Dec
entryDec e = MkDec e.val

step : (x : Int) -> IO (Either String (Sub Entry (\y => entryDec y = decOf x)))
step x = pure (Right (Element (MkEntry x) Refl))

main : IO ()
main = do
  r <- traverseAlike {p = entryDec} {q = decOf} step [1, 2, 3]
  case r of
    Right s => printLn (map val s.fst)
    Left e => putStrLn e
