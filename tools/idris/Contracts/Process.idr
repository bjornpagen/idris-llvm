-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Contracts.Process

import Data.Buffer
import Data.Maybe
import Data.String
import System
import System.Clock
import System.Directory
import System.Escape
import System.File.Buffer

%default total

public export
data Outcome = Passed String | Failed String | Unsupported String | TimedOut String | Unrun String | Compiled String

export
report : Outcome -> (String, String)
report (Passed s) = ("PASSED", s)
report (Failed s) = ("FAILED", s)
report (Unsupported s) = ("UNSUPPORTED", s)
report (TimedOut s) = ("TIMED_OUT", s)
report (Unrun s) = ("UNRUN", s)
report (Compiled s) = ("COMPILED", s)

export
kinds : List String
kinds = map (fst . report . ($ "")) [Passed, Failed, Unsupported, TimedOut, Unrun, Compiled]

export
now : IO Integer
now = do
  MkClock s ns <- clockTime Monotonic
  pure (s * 1000000 + ns `div` 1000)

export
duration : Integer -> String
duration us =
  let cs = (us + 5000) `div` 10000 in
  show (cs `div` 100) ++ "." ++ padLeft 2 '0' (show (cs `mod` 100)) ++ "s"

export
absolute : String -> IO String
absolute path = do
  Just cwd <- currentDir | Nothing => die "cannot locate the working directory"
  pure (if isPrefixOf "/" path then path else cwd ++ "/" ++ path)

export
directory : String -> IO Bool
directory path = do
  Right d <- openDir path | Left _ => pure False
  closeDir d
  pure True

export
covering
text : String -> IO String
text path = do
  Right str <- readFile path | Left err => die (path ++ ": " ++ show err)
  pure str

export
covering
optional : String -> IO String
optional path = if !(exists path) then text path else pure ""

export
covering
bytes : String -> IO (List Bits8)
bytes path = do
  Right buf <- createBufferFromFile path | Left err => die (path ++ ": " ++ show err)
  bufferData' buf

public export
record Budget where
  constructor Limit
  timer : String
  step : Integer
  deadline : Maybe Integer

public export
record Step where
  constructor Capture
  status : Int
  output : String
  errors : String

export
covering
diagnostic : Step -> IO String
diagnostic s = pure (!(text s.errors) ++ !(text s.output))

-- A program may itself return 124. Only the timer's status indicates
-- expiry. The inner shell reports the program's own status separately.
export
covering
invoke : Budget -> String -> String -> String -> String -> String ->
         List String -> IO (Either Outcome Step)
invoke budget label dir input output errors args = do
  started <- now
  let us = maybe budget.step (\end => min budget.step (end - started)) budget.deadline
  if us <= 0 then pure (Left (TimedOut (label ++ " timed out"))) else do
    let span = show (us `div` 1000000) ++ "." ++ padLeft 6 '0' (show (us `mod` 1000000))
        script = "\"$@\" <" ++ escapeArg input ++ " >" ++ escapeArg output ++
                 " 2>" ++ escapeArg errors ++ "\nprintf '%s' \"$?\""
        cmd = [budget.timer, "-k", "2", span, "sh", "-c", script, "contract"] ++ args
    (result, status) <- System.run ("cd " ++ escapeArg dir ++ " && " ++ escapeCmd cmd)
    case (status, parseInteger {a=Int} result) of
      (0, Just rc) => pure (Right (Capture rc output errors))
      (124, _) => pure (Left (TimedOut (label ++ " timed out")))
      (137, _) => pure (Left (TimedOut (label ++ " timed out")))
      _ => pure (Left (Failed (label ++ " launch failed (exit " ++ show status ++ ")")))

export
covering
command : Budget -> String -> String -> List String -> IO (Either Outcome Step)
command budget label tmp = invoke budget label "." "/dev/null" (tmp ++ "/out") (tmp ++ "/err")

export
covering
scratch : (String -> IO Int) -> IO Int
scratch act = do
  root <- absolute (fromMaybe "/tmp" !(getEnv "TMPDIR"))
  (path, 0) <- System.run (escapeCmd ["mktemp", "-d", root ++ "/contracts.XXXXXXXX"])
    | _ => die "cannot create contract workspace"
  let [dir] = lines path | _ => die "invalid contract workspace path"
  status <- act dir
  (_, 0) <- System.run (escapeCmd ["rm", "-rf", dir]) | _ => die "cannot remove contract workspace"
  pure status
