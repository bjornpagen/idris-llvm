module CycleChecks
import Data.DPair
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap as SM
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

data Variant = SelfLoop | Mutual | Restore | Swap | Redirect | Repeat | Forever | Missed | OtherPlace | Fixed

wrap, pair : Ty
wrap = TSum 0
pair = TSum 1

destination : Variant -> FnId
destination SelfLoop = 1
destination OtherPlace = 1
destination _ = 3

loopModule : Variant -> UIRModule
loopModule change =
  let m = input Initial
      place = case change of OtherPlace => MkLoc "Loop.idr" 4 4; _ => MkLoc "Loop.idr" 5 4
      read = allocatedNode 1 ti64 0 [0] (InstField 0 0 0)
      left = allocatedNode 10 ti64 1 [0] (InstField 0 0 1)
      index = allocatedNode 8 ti64 0 [] (InstConst (CBits W64 Signed 0))
      choose = (mkTermNode 2 0 [7] (InstSwitch [(0,1)] 2)).node
      fields : List UOpId
      fields = case change of Swap => [10,1]; _ => [1,10]
      toPair : UOpId -> UOpNode
      toPair = \v => allocatedNode 3 pair 1 [1,v] (InstCon 1 0 FreshCell)
      rebuild : List UOpNode
      rebuild = [left,allocatedNode 11 wrap 1 fields (InstCon 0 0 FreshCell),toPair 11]
      build : List UOpNode
      build = case change of Restore => rebuild; Swap => rebuild; _ => [toPair 0]
      ret = (mkTermNode 4 1 [3] InstReturn).node
      target = destination change
      actual : List UOpId
      actual = case change of Redirect => [6,0,8]; Repeat => [0,0,8]; _ => [0,6,8]
      jump = (mkTermNode 5 2 actual (InstTailCall target (Just place))).node
      args = [MkBlockArg 0 wrap Unique, MkBlockArg 6 wrap Owned, MkBlockArg 7 ti64 Owned]
      loop = MkFnGraph 1 "loop" pair 0 ([read,index,choose] ++ build ++ [ret,jump])
               [ MkRegionNode 0 Nothing RgnFnBody args [] [1] 2
               , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] (map (.nodeId) build) 4
               , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [] 5 ]
      relay : FnId -> FnId -> FnGraph
      relay = \k,t => MkFnGraph k ("relay" ++ show k) pair 0 [(mkTermNode 1 0 [0,6,7] (InstTailCall t Nothing)).node]
                     [MkRegionNode 0 Nothing RgnFnBody args [] [] 1]
      producer = case change of Forever => relay 1 3; _ => loop
      first = allocatedNode 1 pair 0 [0,6,7] (InstCall 1 Nothing)
      entry = MkFnGraph 0 "enter" ti64 0 [first,(mkTermNode 2 0 [1] (InstTailCall 2 Nothing)).node]
                    [MkRegionNode 0 Nothing RgnFnBody args [] [1] 2]
      fs = [entry,producer] ++ filter (\f => f.fnId==2) m.fns
      multi = fs ++ [relay 3 1]
  in case change of
      Missed => MkUIRModule (0 ::: [4]) (boundAt 5) m.sums [] (multi ++ [relay 4 3])
      Fixed => MkUIRModule (0 ::: [3]) (boundAt 4) m.sums [] multi
      _ => if target==1 then MkUIRModule (0 ::: []) (boundAt 3) m.sums [] fs
                        else MkUIRModule (0 ::: []) (boundAt 4) m.sums [] multi

-- An independent read with a mutable reference in its payload.
data Shape = AsIs | Remade | Mutated | NewRef | Unrelated | Fails
shape : Shape -> UIRModule
shape form =
  let ref = TIORef ti64
      args = [MkBlockArg 0 wrap Unique, MkBlockArg 7 ref Owned]
      projs : List UOpNode
      projs = [allocatedNode 1 ti64 0 [0] (InstField 0 0 0), allocatedNode 2 ref 0 [0] (InstField 0 0 1)]
      store : UOpId -> UOpNode
      store = \target => allocatedNode 3 TUnit 0 [target,1] InstStore
      action : List UOpNode
      action = case form of
         Mutated => [store 2]
         Unrelated => [store 7]
         NewRef => [allocatedNode 3 ref 0 [1] (InstAlloc AllocIORef)]
         _ => []
      field : UOpId
      field = case form of NewRef => 3; _ => 2
      wrapIt = allocatedNode 4 wrap 0 [1,field] (InstCon 0 0 FreshCell)
      successor : UOpId
      successor = case form of AsIs => 0; _ => 4
      result = allocatedNode 5 pair 0 [1,successor] (InstCon 1 0 FreshCell)
      body : List UOpNode
      body = case form of
         AsIs => take 1 projs ++ [result]
         Fails => []
         _ => projs ++ action ++ [wrapIt,result]
      term = case form of
         Fails => (mkTermNode 6 0 [] (InstCrash CrashPremiseFalse (MkLoc "Failure.idr" 2 3))).node
         _ => (mkTermNode 6 0 [5] InstReturn).node
      graph = MkFnGraph 1 "inspect" pair 0 (body ++ [term])
                    [MkRegionNode 0 Nothing RgnFnBody args [] (map (.nodeId) body) 6]
  in MkUIRModule (1 ::: []) (boundAt 2) [(0,[[ti64,ref]]),(1,[[ti64,wrap]])] [] [graph]

wellFormed : UIRModule -> Bool
wellFormed m = case checkLinked PhPostArrays noImports m of
  Right _ => True
  Left _ => False

answer : Variant -> Maybe Image
answer c = do
  Element out _ <- offer (observeCalls (loopModule c)) (const False)
  pure out

valid : Variant -> Image -> Bool
valid c = checkOwnerTransfers (observeCalls (loopModule c)) (const False)

changed : Image -> FnId -> Bool
changed image k = case SM.lookup k image.bodies >>= fastRootRegion of
  Just root => case root.args of
    a :: _ => a.argMode == Borrow
    [] => False
  Nothing => False

classCases : List (String,Bool)
classCases =
  let cases = [AsIs,Remade,Mutated,NewRef,Unrelated,Fails]
      inspect = \c => inspectOutcome (shape c) 1
  in [ ("six inputs linked", all (wellFormed . shape) cases)
     , ("original formal", inspect AsIs == ["unchanged"])
     , ("reconstructed", inspect Remade == ["rebuilt"])
     , ("same slot written", inspect Mutated == ["changed"])
     , ("new storage", inspect NewRef == ["fresh"])
     , ("unrelated write unproved", inspect Unrelated == ["unknown"])
     , ("exceptional", inspect Fails == ["exceptional"]) ]

cycleCases : List (String,Bool)
cycleCases =
  let cases = [SelfLoop,Mutual,Restore,Swap,Redirect,Repeat,Forever,Missed,OtherPlace,Fixed]
      reject = \c => isNothing (answer c)
      stale = \c,im => not (valid c im)
      dropClaim : Image -> Bool
      dropClaim = \im => not (valid SelfLoop ({receipts $= filter (\e => e.worker /= e.caller)} im))
  in ("all cyclic inputs linked",all (wellFormed . loopModule) cases) ::
     case (answer SelfLoop,answer Mutual,answer Restore) of
       (Just s, Just m, Just r) =>
          [ ("self with grounded exit", valid SelfLoop s && length s.receipts == 2 && changed s 1)
          , ("mutual with grounded exit", valid Mutual m && length m.receipts == 3 && all (changed m) [1,3])
          , ("mutual reconstructed exit", valid Restore r && length r.receipts == 3 && all (changed r) [1,3])
          , ("dropped self receipt", dropClaim s)
          , ("different recursive blame", isJust (answer OtherPlace) && stale OtherPlace s)
          , ("changed fields", reject Swap && stale Swap m)
          , ("substituted backedge", reject Redirect && stale Redirect m)
          , ("duplicated actual", reject Repeat && stale Repeat m)
          , ("no ground", reject Forever && stale Forever m)
          , ("unsatisfied external use", reject Missed && stale Missed m)
          , ("root in component", reject Fixed && stale Fixed m)
          , ("protected member", not (checkOwnerTransfers (observeCalls (loopModule Mutual)) (== 3) m)) ]
       _ => [("expected cyclic transfers",False)]

export
verifyCycles : IO ()
verifyCycles = do
  let checks = classCases ++ cycleCases
  traverse_ (\p => putStrLn (fst p ++ " " ++ show (snd p))) checks
  unless (length checks==20 && all snd checks) (die "invalid cyclic transfer")
