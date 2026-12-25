-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main
import Array
import Array.ML
import System
%default total

views : Extents [<x,y] -> Nat -> IO ()
views dims size = do
  let at = \off => stridedView 7 dims off 2 1 RowMajor F32 CallerInput KeepStrided
                         (tabulate [<size] (const (the Nat 1)))
  Right v <- pure (at size) | _ => die "empty one-past view refused"
  unless ((transposeView v).backingId == 7) $ die "transpose relabeled storage"
  Left err <- pure (at (S size)) | _ => die "empty view past end accepted"
  unless (err.why == InvalidBounds) $ die (show err)

export
checkViews : IO ()
checkViews = for_ [0,4] $ \n => views [<0,2] n *> views [<2,0] n *> views [<0,0] n

main : IO ()
main = checkViews *> putStrLn "views passed"
