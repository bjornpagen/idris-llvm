module ExitChecks

import Data.DPair
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Samples
import System
import UOp.Arena
import UOp.Bits
import UOp.Control
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Literal
import UOp.Module
import UOp.Op
import UOp.Pass.Carrier
import UOp.Pass.DirectResult.Owner
import UOp.RustAbi
import UOp.Types

%default total

data ExitCase = Sole | Shared | PublicTarget | ChangedCause | ChangedLoc | Diverges

whereAt : Loc
whereAt = MkLoc "Exit.idr" 8 4

fixture : ExitCase -> UIRModule
fixture edit =
  let m = input Initial
      wrap = TSum 0
      pair = TSum 1
      cause = case edit of ChangedCause => CrashNoClauseMatched; _ => CrashPremiseFalse
      loc = case edit of ChangedLoc => MkLoc "Exit.idr" 9 4; _ => whereAt
      leaf = case edit of
        Diverges => (mkTermNode 0 0 [] (InstTailCall 3 Nothing)).node
        _ => (mkTermNode 0 0 [] (InstCrash cause loc)).node
      fail = MkFnGraph 3 "blocked" pair 0 [leaf] [MkRegionNode 0 Nothing RgnFnBody [] [] [] 0]
      other = MkFnGraph 4 "other" pair 0 [(mkTermNode 0 0 [] (InstTailCall 3 Nothing)).node]
                [MkRegionNode 0 Nothing RgnFnBody [] [] [] 0]
      reader = MkFnGraph 1 "reader" pair 0
        [ allocatedNode 1 ti64 0 [0] (InstField 0 0 0)
        , (mkTermNode 2 0 [1] (InstSwitch [(1,1)] 2)).node
        , allocatedNode 3 pair 1 [1,0] (InstCon 1 0 FreshCell)
        , (mkTermNode 4 1 [3] InstReturn).node
        , (mkTermNode 5 2 [] (InstTailCall 3 (Just (MkLoc "Call.idr" 10 5)))).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 wrap Unique] [] [1] 2
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [3] 4
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [] 5 ]
      functions = map (\f => if f.fnId == 1 then reader else f) m.fns ++ [fail]
  in case edit of
       Sole => MkUIRModule (0 ::: []) (boundAt 4) m.sums [] functions
       PublicTarget => MkUIRModule (0 ::: [3]) (boundAt 4) m.sums [] functions
       _ => MkUIRModule (0 ::: [4]) (boundAt 5) m.sums [] (functions ++ [other])

offered : ExitCase -> Maybe Image
offered edit = do
  Element out _ <- offer (observeCalls (fixture edit)) (const False)
  pure out

independent : ExitCase -> Image -> Bool
independent edit = checkOwnerTransfers (observeCalls (fixture edit)) (const False)

good : ExitCase -> Bool
good edit = case checkLinked PhPostArrays noImports (fixture edit) of
  Left _ => False
  Right _ => True

observations : List (String,Bool)
observations = case (offered Sole, offered Shared) of
  (Just single,Just both) =>
    let retained = SM.keys both.bodies == [0,1,2] && null (SS.toList both.removed)
        crash = case SM.lookup 1 both.bodies of
          Nothing => False
          Just f => f.retTy == ti64 && any (\n => n.instr == InstCrash CrashPremiseFalse whereAt) f.nodes
        stale = \c => isJust (offered c) && not (independent c both)
    in [ ("originals are linked", all good [Sole,Shared,PublicTarget,ChangedCause,ChangedLoc,Diverges])
       , ("sole failure removed", SS.toList single.removed == [3] && independent Sole single)
       , ("shared failure remains", retained && independent Shared both)
       , ("same exceptional exit", crash)
       , ("shared failure cannot be retired", not (independent Shared single))
       , ("new failure cannot use old source", stale ChangedLoc)
       , ("new failure cannot use old cause", stale ChangedCause)
       , ("fixed target blocks transfer", isNothing (offered PublicTarget) && not (independent PublicTarget both))
       , ("cycle cannot stand for a crash", isNothing (offered Diverges) && not (independent Diverges both))
       , ("prior claim blocks transfer", not (checkOwnerTransfers (observeCalls (fixture Shared)) (== 3) both)) ]
  _ => [("missing exceptional transfer",False)]

export
verifyExits : IO ()
verifyExits = do
  traverse_ (\p => putStrLn (fst p ++ " " ++ show (snd p))) observations
  unless (all snd observations) (die "invalid exceptional transfer")
