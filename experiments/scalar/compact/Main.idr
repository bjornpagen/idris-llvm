-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

import System
import System.File
import System.File.Buffer
import Data.Buffer
import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Module
import UOp.Op
import UOp.ExtSym
import UOp.Types
import UOp.Wire
import UOp.Codec
import UOp.TargetProofs
import UOp.Rust
import Storage

save : String -> UIRModule -> IO ()
save path m = do
  Right () <- writeFile (path ++ ".txt") (printModuleAscii m) | Left _ => die path
  pure ()

-- Change only the resumed scalar. In the reference version reread the
-- actual returned owner instead. Both variants must pass ordinary linkage.
inject : Maybe FnId -> FnId -> UOpId -> UIRModule -> UIRModule
inject keep caller prior m = {fns $= map mutate} m where
  change : UOpNode -> UOpNode
  change n = case (n.instr,n.src) of
    (InstTailCall k place,[bound,ctx,_,v]) => case keep of
      Nothing => retargetCall n k [bound,ctx,prior,v]
      Just resume => retargetCall n resume [bound,v,ctx]
    _ => n
  mutate : FnGraph -> FnGraph
  mutate f = if f.fnId == caller then {nodes $= map change} f else f

check : (imports : RustRegistry) -> String -> UIRModule -> IO (VerifiedModule PhPostArrays imports)
check imports name m = do
  Right g <- pure (verifyModule PhPostArrays imports m) | Left e => die (name ++ " did not link: " ++ show e)
  pure g

accept : RustRegistry -> String -> IO ()
accept imports name = do
  Right raw <- createBufferFromFile (name ++ ".uir") | Left _ => die name
  Right m <- pure (decodeModule !(bufferData' raw)) | Left e => die (show e)
  g <- check imports name m
  entry :: _ <- pure g.mod.fns | _ => die name
  let candidate : UOpNode -> Maybe (UOpNode, Storage.Offer imports g.mod)
      candidate n = do
        guard (n.op == OpCall)
        next <- Storage.propose imports g entry.fnId n.nodeId
        pure (n,next)
      expected = elem name ["original","permuted","signed","client"]
  [(site,offer)] <- pure (mapMaybe candidate entry.nodes)
    | [] => if expected then die name else putStrLn (name ++ " admitted unchanged")
    | _ => die "multiple edits"
  unless expected (die name)
  [_,_,_,_,old] <- pure site.src | _ => die "seed"
  Just r <- pure (lookupRegion site.home entry.regions) | _ => die name
  Just end <- pure (lookupNode r.term entry.nodes) | _ => die name
  InstTailCall resume _ <- pure end.instr | _ => die name
  let next = Storage.proposed offer
  changed <- check imports name next
  stale <- check imports "stale" (inject Nothing entry.fnId old next)
  reference <- check imports "reread" (inject (Just resume) entry.fnId old next)
  let ok = Storage.authorized offer
  unless (ok changed && not (ok stale) && not (ok reference)) (die (name ++ " certificate"))
  save (name ++ ".before") g.mod
  save (name ++ ".after") changed.mod
  save (name ++ ".stale") stale.mod
  save (name ++ ".reference") reference.mod
  putStrLn (name ++ " admitted certified stale-refused reread-control")

main : IO ()
main = do
  _ :: runtime :: args <- getArgs | _ => die "missing cases"
  Right raw <- createBufferFromFile (runtime ++ "/idris_rt.r2i") | Left _ => die "missing manifest"
  Right rt <- pure (decodeRustPackage (targetHardware defaultHostTarget) runtime !(bufferData' raw)) | Left e => die (show e)
  Right imports <- pure (rustLeaves [rt]) | Left e => die (show e)
  traverse_ (accept imports) args
