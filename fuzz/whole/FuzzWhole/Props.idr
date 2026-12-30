-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Three whole-program `Test.Search` properties with 3-way `Oracle.agree`.
module FuzzWhole.Props

import Data.List
import Data.Nat
import FuzzWhole.Emit
import FuzzWhole.Gen
import FuzzWhole.IR
import FuzzWhole.Model
import Test.Search
import Test.Search.Native

%default total

runNative3Way : NativeMode -> String -> String -> String -> List String -> Either String ()
runNative3Way mode model src input pkgs =
  unsafePerformIO (compareNative mode model (FromSource src input pkgs))

------------------------------------------------------------------------------
-- Property 1: Whole-Program Primitive Semantics (`whole-primitives`)
------------------------------------------------------------------------------

checkPrimProg : PrimProg -> Either String (List (Situation PrimFeat))
checkPrimProg p = do
  runNative3Way Original (evalPrimProg p) (emitPrimProg p) (primProgStdin p) []
  Right (map (Single . primItemFeat) p.items)

hasSignedArith : PrimProg -> Bool
hasSignedArith p = any (\case ItemSigned _ SAdd _ _ => True; ItemSigned _ SDiv _ _ => True; _ => False) p.items

hasMultiByteLen : PrimProg -> Bool
hasMultiByteLen p = any (\case ItemString SLen xs _ => any (\a => atomUtf8Bytes a > 1) xs; _ => False) p.items

public export
wholePrimitivesProperty : NamedProperty
wholePrimitivesProperty = named "whole-primitives" $ explore $ MkExploreSpec
  (Plain genPrimProg)
  (map Single (allFiniteList PrimFeat))
  checkPrimProg show []
  [ MkKill "wrong-model-arith" "corrupting Int/Int64 arithmetic in the model must be caught against compiled native binaries"
      (\p => if hasSignedArith p then runNative3Way (ChangeModel (evalPrimProgBadArith p)) (evalPrimProg p) (emitPrimProg p) (primProgStdin p) [] else Right ())
  , MkKill "wrong-string-utf8-len" "counting UTF-8 bytes instead of Unicode scalars for String length must be caught against native runtime"
      (\p => if hasMultiByteLen p then runNative3Way (ChangeModel (evalPrimProgBadUtf8Len p)) (evalPrimProg p) (emitPrimProg p) (primProgStdin p) [] else Right ()) ]
  (MkBudget 10 10 (Just 12) (Bounded 60))

------------------------------------------------------------------------------
-- Property 2: ADTs, Wide Records, Closures, Recursion, TRMC & Perceus Reuse
------------------------------------------------------------------------------

collectAdtFeats : AdtProg -> List (Situation AdtFeat)
collectAdtFeats p = concatMap sceneFeats p.scenes
  where
    sceneFeats : AdtScene -> List (Situation AdtFeat)
    sceneFeats (SceneSumTree _ _)       = [Single afSumTree]
    sceneFeats (SceneWideRec _ _ _ _)   = [Single afWideRec]
    sceneFeats (SceneClosure _ _ Z)     = [Single afClosureUnused]
    sceneFeats (SceneClosure _ _ (S _)) = [Single afClosure]
    sceneFeats (SceneTRMCList _ _ False) = [Single afTRMCMap]
    sceneFeats (SceneTRMCList _ _ True)  = [Single afTRMCFilter]
    sceneFeats (SceneSharedUnique _ _ _) = [Single afSharedUpdate, Single afUniqueReuse]

public export
wholeAdtProperty : NamedProperty
wholeAdtProperty = named "whole-adt-closures-trmc" $ explore $ MkExploreSpec
  (Plain genAdtProg)
  (map Single (allFiniteList AdtFeat))
  (\p => runNative3Way Original (evalAdtProg p) (emitAdtProg p) (show p.seedInput ++ "\n") [] >> Right (collectAdtFeats p))
  show []
  [ MkKill "wrong-adt-closure" "off-by-1 closure capture evaluation must be caught against compiled native binaries"
      (\p => if any (\case SceneClosure _ _ (S _) => True; _ => False) p.scenes
             then runNative3Way (ChangeModel (evalAdtProgBadClosure p)) (evalAdtProg p) (emitAdtProg p) (show p.seedInput ++ "\n") []
             else Right ()) ]
  (MkBudget 8 10 (Just 10) (Bounded 60))

------------------------------------------------------------------------------
-- Property 3: `Linear.ST` Randomized Mutation/Query Loops (`whole-linear-st`)
------------------------------------------------------------------------------

collectSTFeats : STProg -> List (Situation STFeat)
collectSTFeats p =
  let base = map (Single . cmdFeat) p.cmds
      pushes = length (filter (\case CmdVecPush _ => True; CmdVecStrPush _ => True; _ => False) p.cmds)
  in base ++ (if pushes >= 5 then [Single sfVecGrow] else [])
  where
    cmdFeat : STCmd -> STFeat
    cmdFeat (CmdRefWrite _)    = sfRef;   cmdFeat (CmdRefMod _)    = sfRef;   cmdFeat CmdRefRead       = sfRef
    cmdFeat (CmdArrWrite _ _)  = sfArray; cmdFeat (CmdArrMod _ _)  = sfArray; cmdFeat (CmdArrSwap _ _) = sfArray; cmdFeat (CmdArrRead _) = sfArray
    cmdFeat (CmdArrStrWr _ _)  = sfArrayStr; cmdFeat (CmdArrStrRd _) = sfArrayStr
    cmdFeat (CmdVecPush _)     = sfVec; cmdFeat CmdVecPop = sfVec; cmdFeat (CmdVecWrite _ _) = sfVec
    cmdFeat (CmdVecRead _)     = sfVec; cmdFeat CmdVecClear = sfVec; cmdFeat (CmdVecStrPush _) = sfVec; cmdFeat CmdVecStrPop = sfVec
    cmdFeat (CmdTblInsert _ _) = sfTable; cmdFeat (CmdTblDelete _) = sfTable; cmdFeat (CmdTblLookup _) = sfTable
    cmdFeat (CmdTblMod _ _)    = sfTable; cmdFeat CmdTblClear = sfTable; cmdFeat (CmdTblStrIns _ _) = sfTable; cmdFeat (CmdTblStrDel _) = sfTable
    cmdFeat (CmdBsSet _ _)     = sfBitSet; cmdFeat (CmdBsClear _ _) = sfBitSet; cmdFeat (CmdBsTest _ _) = sfBitSet
    cmdFeat CmdBsUnion         = sfBitSetOps; cmdFeat CmdBsIntersect = sfBitSetOps

public export
wholeSTProperty : NamedProperty
wholeSTProperty = named "whole-linear-st" $ explore $ MkExploreSpec
  (Plain genSTProg)
  (map Single (allFiniteList STFeat))
  (\p => runNative3Way Original (evalSTProg p) (emitSTProg p) (show p.seedInput ++ "\n") ["idris-linear", "idris-array"] >> Right (collectSTFeats p))
  show []
  [ MkKill "wrong-starray-update" "dropping STArray updates must be caught against compiled native binaries"
      (\p => if evalSTProg p /= evalSTProgBadArray p
             then runNative3Way (ChangeModel (evalSTProgBadArray p)) (evalSTProg p) (emitSTProg p) (show p.seedInput ++ "\n") ["idris-linear", "idris-array"]
             else Right ()) ]
  (MkBudget 8 10 (Just 10) (Bounded 60))
