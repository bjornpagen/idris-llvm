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
import UOp.Pass.DirectResult.Owner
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

-- Split a complete synthetic test subject into the sparse revision used by
-- the optimizer. This harness tests the overlay, not the producer of it.
between : {m : UIRModule} -> LinkedProof PhPostArrays imports m -> UIRModule -> Image
between {m} lp after =
  let (prior,more) = partition (within m.nextFn . (.fnId)) after.fns
      keep : FnGraph -> Bool
      keep f = maybe False (same f . checkedGraph) (linkedBody lp f.fnId)
      changed = filter (not . keep) prior
      present = SS.fromList (map (.fnId) prior)
      retired = filter (not . flip SS.contains present . (.fnId)) m.fns
      row : FnGraph -> (FnId,FnGraph)
      row f = (f.fnId,f)
  in Rewired (SM.fromList (map row changed)) (SS.fromList (map (.fnId) retired)) [] (map row more)

apply : UIRModule -> Image -> UIRModule
apply m image =
  let visit : FnGraph -> Maybe FnGraph
      visit f = if SS.contains f.fnId image.removed then Nothing
                else Just (fromMaybe f (SM.lookup f.fnId image.bodies))
      extra = map snd image.extra
  in { fns := mapMaybe visit m.fns ++ extra, nextFn := spanning (.fnId) m.nextFn extra } m

accept : (imports : RustRegistry) -> (prior : UIRModule) ->
         LinkedProof PhPostArrays imports prior -> String -> IO ()
accept imports prior lp name = do
  m <- load name
  let image = between lp m
      assembled = apply prior image
  unless (m == assembled && all id (zipWith same m.fns assembled.fns)) (die (name ++ " overlay input"))
  entry :: _ <- pure m.fns | _ => die name
  Just overlay <- pure (Storage.overlay prior lp image) | Nothing => die name
  let candidate : UOpNode -> Maybe (UOpNode, Storage.Offer overlay)
      candidate n = do
        guard (n.op == OpCall)
        next <- Storage.propose overlay entry.fnId n.nodeId
        pure (n,next)
      expected = elem name ["original","permuted","signed","client","unrelated"]
      offers = mapMaybe candidate entry.nodes
  case name == "signature" of
    True => do
      Left err <- pure (checkLinked PhPostArrays imports m) | Right _ => die name
      [resume] <- pure (mapMaybe (\n => case n.instr of InstTailCall k _ => Just k; _ => Nothing) entry.nodes)
        | _ => die name
      unless (isJust (linkedBody lp resume) && isNothing (SM.lookup resume image.bodies)
        && not (Storage.resolves overlay resume) && null offers) (die name)
      putStrLn (name ++ " stale retained caller refused " ++ show err)
      pure ()
    False => do
      _ <- check imports name m
      [(site,offer)] <- pure offers
        | [] => if expected then die name else putStrLn (name ++ " admitted unchanged")
        | _ => die "multiple edits"
      unless expected (die name)
      [_,_,_,_,old] <- pure site.src | _ => die "seed"
      Just r <- pure (lookupRegion site.home entry.regions) | _ => die name
      Just end <- pure (lookupNode r.term entry.nodes) | _ => die name
      InstTailCall resume _ <- pure end.instr | _ => die name
      let next = apply prior (Storage.replacement overlay offer)
      unless (length next.fns + 2 == length m.fns) (die name)
      changed <- check imports name next
      stale <- check imports "stale" (inject Nothing entry.fnId old next)
      reference <- check imports "reread" (inject (Just resume) entry.fnId old next)
      let ok : VerifiedModule PhPostArrays imports -> Bool
          ok after = next == after.mod && all id (zipWith same next.fns after.mod.fns)
      unless (ok changed && not (ok stale) && not (ok reference)) (die (name ++ " certificate"))
      save (name ++ ".before") m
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
  prior <- load "prior"
  Right lp <- pure (checkLinked PhPostArrays imports prior) | Left e => die (show e)
  save "prior" prior
  traverse_ (accept imports prior lp) args
