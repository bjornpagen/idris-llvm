-- expect-stdout: flush-short: False True True\n70\nwrite-long: False True True\n70\noverflow-short: True True\n70\nwrite-buffer: True True\n70\nputstr-overflow: True True\n70\nputchar-overflow: True True\n70\nstderr-error: False True True\n0\nbroken-pipe: 141\n0\n
module Main

-- Non-EPIPE write errors on stdout and stderr set the stream's error flag,
-- record errno, and fail fPutStr, writeBufferData, and fflush (observed via
-- fileError). EPIPE on stdout still terminates the process with SIGPIPE (141)
-- and nothing on stderr.

import Data.Buffer
import System
import System.Errno
import System.File

doublings : Nat -> String -> String
doublings Z s = s
doublings (S k) s = doublings k (s ++ s)

isGenericErrno : Either FileError () -> Bool
isGenericErrno (Left (GenericFileError e)) = e /= 0
isGenericErrno _ = False

-- Write 1 KiB chunks until the runtime buffer flushes and fails on the
-- unwritable stdout (exceeds both 4 KiB and 16 KiB page sizes).
overflowLoop : Nat -> String -> IO (Either FileError ())
overflowLoop Z _ = pure (Right ())
overflowLoop (S k) chunk = do
  Right () <- fPutStr stdout chunk
    | Left err => pure (Left err)
  overflowLoop k chunk

putChars : Int -> IO ()
putChars n =
  if n <= 0
     then pure ()
     else do
       putChar 'x'
       putChars (n - 1)

pipeLoop : Int -> String -> IO ()
pipeLoop n line =
  if n <= 0
     then ignore (fPutStrLn stderr "pipe-survived")
     else do
       ignore (fPutStrLn stdout line)
       fflush stdout
       pipeLoop (n - 1) line

runChild : String -> IO ()
runChild "flush-short" = do
  before <- fileError stdout
  Right () <- fPutStr stdout "short\n"
    | Left _ => do
        ignore (fPutStrLn stderr "flush-short: unexpected-write-fail")
        exitWith (ExitFailure 70)
  fflush stdout
  after <- fileError stdout
  err <- getErrno
  ignore (fPutStrLn stderr ("flush-short: " ++ show before ++ " " ++ show after ++ " " ++ show (err /= 0)))
  exitWith (ExitFailure 70)
runChild "write-long" = do
  before <- fileError stdout
  res <- fPutStr stdout (doublings 15 "a")
  after <- fileError stdout
  ignore (fPutStrLn stderr ("write-long: " ++ show before ++ " " ++ show (isGenericErrno res) ++ " " ++ show after))
  exitWith (ExitFailure 70)
runChild "overflow-short" = do
  res <- overflowLoop 32 (doublings 10 "b")
  after <- fileError stdout
  ignore (fPutStrLn stderr ("overflow-short: " ++ show (isGenericErrno res) ++ " " ++ show after))
  exitWith (ExitFailure 70)
runChild "write-buffer" = do
  Just buf <- newBuffer 32768
    | Nothing => do
        ignore (fPutStrLn stderr "write-buffer: no-buffer")
        exitWith (ExitFailure 70)
  res <- writeBufferData stdout buf 0 32768
  after <- fileError stdout
  let ok = case res of
        Left (FileWriteError, 0) => True
        _ => False
  ignore (fPutStrLn stderr ("write-buffer: " ++ show ok ++ " " ++ show after))
  exitWith (ExitFailure 70)
runChild "putstr-overflow" = do
  putStr (doublings 15 "c")
  after <- fileError stdout
  err <- getErrno
  ignore (fPutStrLn stderr ("putstr-overflow: " ++ show after ++ " " ++ show (err /= 0)))
  exitWith (ExitFailure 70)
runChild "putchar-overflow" = do
  putChars 17000
  after <- fileError stdout
  err <- getErrno
  ignore (fPutStrLn stderr ("putchar-overflow: " ++ show after ++ " " ++ show (err /= 0)))
  exitWith (ExitFailure 70)
runChild "stderr-error" = do
  before <- fileError stderr
  res <- fPutStr stderr "fail\n"
  after <- fileError stderr
  putStrLn ("stderr-error: " ++ show before ++ " " ++ show (isGenericErrno res) ++ " " ++ show after)
runChild "broken-pipe" = pipeLoop 2000 (doublings 10 "x")
runChild other = ignore (fPutStrLn stderr ("unknown mode: " ++ other))

runReadOnlyStdout : String -> String -> IO ()
runReadOnlyStdout self mode = do
  (out, status) <- System.run (escapeArg self ++ " " ++ mode ++ " 2>&1 1</dev/null")
  putStr out
  printLn status

main : IO ()
main = do
  args <- getArgs
  case args of
    [self] => do
      runReadOnlyStdout self "flush-short"
      runReadOnlyStdout self "write-long"
      runReadOnlyStdout self "overflow-short"
      runReadOnlyStdout self "write-buffer"
      runReadOnlyStdout self "putstr-overflow"
      runReadOnlyStdout self "putchar-overflow"
      (errOut, errStatus) <- System.run (escapeArg self ++ " stderr-error 2</dev/null")
      putStr errOut
      printLn errStatus
      (pipeOut, pipeStatus) <- System.run
        ("{ { " ++ escapeArg self ++ " broken-pipe 2>&3; printf '%d\\n' \"$?\" >&3; } | head -c 1 >/dev/null; } 3>&1")
      putStr ("broken-pipe: " ++ pipeOut)
      printLn pipeStatus
    [_, mode] => runChild mode
    _ => putStrLn "unexpected args"
