-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

import System
import System.File
import System.File.Buffer
import Data.Buffer
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import UOp.Pass.Carrier
import Local
import UOp.Arena
import UOp.Module
import UOp.Literal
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

place : UOpNode -> Maybe Loc
place n = case n.instr of
  InstCall _ l => l
  InstTailCall _ l => l
  _ => Nothing

check : (imports : RustRegistry) -> String -> UIRModule -> IO (VerifiedModule PhPostArrays imports)
check imports name m = do
  Right g <- pure (verifyModule PhPostArrays imports m) | Left e => die (name ++ " did not link: " ++ show e)
  pure g

load : String -> IO UIRModule
load name = do
  Right raw <- createBufferFromFile (name ++ ".uir") | Left _ => die name
  Right m <- pure (decodeModule !(bufferData' raw)) | Left e => die (show e)
  pure m

same : FnGraph -> FnGraph -> Bool
same a b = a == b && map place a.nodes == map place b.nodes

apply : UIRModule -> Image -> UIRModule
apply m image =
  let visit : FnGraph -> Maybe FnGraph
      visit f = if SS.contains f.fnId image.removed then Nothing
                else Just (fromMaybe f (SM.lookup f.fnId image.bodies))
      extra = map snd image.extra
  in { fns := mapMaybe visit m.fns ++ extra, nextFn := spanning (.fnId) m.nextFn extra } m


-- The real owner producer sees the admitted predecessor. The harness mirrors
-- the sparse revision and checks linkage independently on the complete result.
witness : (imports : RustRegistry) -> (d : Demands) -> Subject d -> String -> IO ()
witness imports d before name = do
  Just pick <- pure (Local.offer d (const False)) | Nothing => die (name ++ " missing owner image")
  let prior = demandProgram d
      image = Local.image pick
      m = apply prior image
  _ <- check imports name m
  save (name ++ ".before") m
  putStrLn (name ++ " changed " ++ show (length (SM.keys image.bodies))
    ++ " retired " ++ show (length (SS.toList image.removed)) ++ " new " ++ show (length image.extra)
    ++ " transfer receipts " ++ show (length image.receipts))
  Just view <- pure (Storage.overlay d before pick) | Nothing => die name
  let candidate : FnGraph -> UOpNode -> Maybe (FnGraph,UOpNode,Storage.Offer view)
      candidate entry n = do
        guard (n.op == OpCall)
        next <- Storage.propose view entry.fnId n.nodeId
        pure (entry,n,next)
      expected = elem name ["original","permuted","signed","client"]
      offers = concatMap (\f => mapMaybe (candidate f) f.nodes) (SM.values image.bodies)
  [(entry,site,receipt)] <- pure offers
    | [] => if expected then die name else putStrLn (name ++ " admitted unchanged")
    | _ => die "multiple edits"
  unless expected (die name)
  [_,_,_,_,old] <- pure site.src | _ => die "seed"
  Just r <- pure (lookupRegion site.home entry.regions) | _ => die name
  Just end <- pure (lookupNode r.term entry.nodes) | _ => die name
  InstTailCall resume _ <- pure end.instr | _ => die name
  let next = apply prior (Storage.replacement view receipt)
  unless (length next.fns + 2 == length m.fns) (die name)
  changed <- check imports name next
  stale <- check imports "stale" (inject Nothing entry.fnId old next)
  reference <- check imports "reread" (inject (Just resume) entry.fnId old next)
  let ok : VerifiedModule PhPostArrays imports -> Bool
      ok after = next == after.mod && all id (zipWith same next.fns after.mod.fns)
  unless (ok changed && not (ok stale) && not (ok reference)) (die (name ++ " certificate"))
  save (name ++ ".after") changed.mod
  save (name ++ ".stale") stale.mod
  save (name ++ ".reference") reference.mod
  putStrLn (name ++ " admitted certified stale-refused reread-control")

accept : RustRegistry -> String -> IO ()
accept imports name = do
  prior <- load name
  let d = observeCalls prior
  Right lp <- pure (checkLinked PhPostArrays imports (demandProgram d)) | Left e => die (show e)
  save (name ++ ".prior") prior
  witness imports d (Storage.subject d lp) name

main : IO ()
main = do
  _ :: runtime :: args <- getArgs | _ => die "missing cases"
  Right raw <- createBufferFromFile (runtime ++ "/idris_rt.r2i") | Left _ => die "missing manifest"
  Right rt <- pure (decodeRustPackage (targetHardware defaultHostTarget) runtime !(bufferData' raw)) | Left e => die (show e)
  Right imports <- pure (rustLeaves [rt]) | Left e => die (show e)
  traverse_ (accept imports) args
