-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Options.Log

import public Data.List
import Data.List1
import public Data.Maybe
import Data.String
import Libraries.Utils.String

%default total

||| How much of what topics a module logs; no topic stands for all of them.
public export
record LogLevel where
  constructor MkLogLevel
  topics : List String
  verbosity : Nat

export
mkLogLevel' : Maybe (List1 String) -> Nat -> LogLevel
mkLogLevel' ps n = MkLogLevel (maybe [] forget ps) n

||| A log level is show as `P.Q.R:N` where `P`, `Q` and `R` are topics and `N` is
||| a verbosity level. If there are no topics then we simply print `N`.
export
Show LogLevel where

  show (MkLogLevel ps n) = case ps of
    [] => show n
    _  => fastConcat (intersperse "." ps) ++ ":" ++ show n

export
parseLogLevel : String -> Maybe LogLevel
parseLogLevel str = do
  (c, n) <- let nns = split (== ':') str
                n = head nns
                ns = tail nns in
                case ns of
                     [] => pure (MkLogLevel [], n)
                     [ns] => pure (MkLogLevel (if n == "" then [] else forget (split (== '.') n)), ns)
                     _ => Nothing
  lvl <- parseNatural n
  pure $ c (fromInteger lvl)
