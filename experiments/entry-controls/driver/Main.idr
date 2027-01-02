module Main
import System
import System.File
import System.File.Buffer
import Data.Buffer
import Data.List
import UOp.Arena
import UOp.Module
import UOp.Op
import UOp.ExtSym
import UOp.Types
import UOp.TargetProofs
import UOp.Wire
import UOp.Rust
import UOp.Pass.Pipeline
import UOp.Pass.FrameCycles

bytes : String -> IO (List Bits8)
bytes p = do
  Right b <- createBufferFromFile p | Left _ => die ("read " ++ p)
  bufferData' b

fill : Buffer -> Int -> List Bits8 -> IO ()
fill _ _ [] = pure ()
fill buf idx (b :: bs) = setBits8 buf idx b >> fill buf (idx + 1) bs

chunk : File -> List Bits8 -> IO ()
chunk h bs = do
  let n = cast {to=Int} (length bs)
  Just buf <- newBuffer n | Nothing => die "buffer"
  fill buf 0 bs
  Right () <- writeBufferData h buf 0 n | Left _ => die "write"
  pure ()

writeBodies : File -> List FnGraph -> IO ()
writeBodies _ [] = pure ()
writeBodies h (fg :: rest) = do
  chunk h (encodeFnBody fg)
  writeBodies h rest

save : String -> UIRModule -> IO ()
save p m = do
  putStrLn (p ++ " : " ++ show (length m.fns) ++ " fns, " ++ show (length m.sums) ++ " sums")
  Right (output, _) <- pure (numbered m) | Left e => die (show e)
  Right h <- openFile p WriteTruncate | Left _ => die ("open " ++ p)
  chunk h (encodeModuleHeader output [])
  writeBodies h output.fns
  closeFile h

stage : String -> Either PipelineError a -> IO a
stage name result = do
  Right x <- pure result | Left e => die (show e)
  ignore (fPutStrLn stderr name)
  pure x

go : (target : HwTarget) -> (imports : RustRegistry) -> String -> UIRModule -> IO ()
go target imports path m = do
  Right linked <- pure (checkLinked PhPreDefunc imports m) | Left err => die (show err)
  let src = the (PassInput target imports) (PlanInput (MkVerifiedModule m linked) ProgramImage True "Front/Main.idr" Inspection)
  (front, _) <- stage "arrays" (prepareFunctions OptNotesOff False target imports src)
  planned <- stage "frames" (finishProgram src front (\_, _, p => p))
  putStrLn (show (pipelineStats planned))
  save path (emissionModule planned)
main : IO ()
main = do
  [_, input, output, runtime] <- getArgs | _ => die "replay input.uir output.uir runtime-dir"
  let target = targetHardware defaultHostTarget
  Right rt <- pure (decodeRustPackage target runtime !(bytes (runtime ++ "/idris_rt.r2i"))) | Left e => die (show e)
  Right imports <- pure (rustLeaves [rt]) | Left e => die (show e)
  Right m <- pure (decodeModule !(bytes input)) | Left e => die (show e)
  go target imports output m
