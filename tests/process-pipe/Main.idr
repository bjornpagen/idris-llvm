-- expect-stdout: ready\nBj\xc3\xb8rn\n(7, 23)\n
module Main

import System
import System.File

-- Capture merged output with no final newline. The second child must see
-- EOF before it can finish copying the text and return its own status.
main : IO ()
main = do
  (text, first) <- System.run "(printf 'ready\\n'; printf 'Bjørn' >&2; exit 7) 2>&1"
  Right child <- popen "cat && exit 23" WriteTruncate
    | Left _ => putStrLn "open failed"
  sent <- fPutStrLn child text
  second <- pclose child
  Right () <- pure sent
    | Left _ => putStrLn "write failed"
  printLn (first, second)
