-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Three whole-program `Test.Search` properties with 3-way `Oracle.agree`
||| (`PureModel` == `Native -O3 --checked` == `Native --no-opt --checked`),
||| required `Situation` coverage, and Witness-phase planted `Kill`s:
|||   1. `whole-primitives`: 10 primitive types (const + runtime stdin).
|||   2. `whole-adt-closures-trmc`: ADTs, wide records, closures, TRMC, reuse.
|||   3. `whole-linear-st`: `STRef`, `STArray`, `STVec`, `STTable`, `STBitSet`.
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

verify3WayNative : String -> String -> String -> List String -> Either String ()
verify3WayNative model src input pkgs =
  unsafePerformIO (compareNative Original model (FromSource src input pkgs))

checkMutant : String -> String -> String -> String -> List String -> Either String ()
checkMutant good bad src input pkgs =
  unsafePerformIO (compareNative (ChangeModel bad) good (FromSource src input pkgs))

------------------------------------------------------------------------------
-- Property 1: Whole-Program Primitive Semantics (`whole-primitives`)
------------------------------------------------------------------------------

collectPrimFeats : PrimProg -> List (Situation PrimFeat)
collectPrimFeats p = map (Single . primItemFeat) p.items

checkPrimProg : PrimProg -> Either String (List (Situation PrimFeat))
checkPrimProg p = do
  verify3WayNative (evalPrimProg p) (emitPrimProg p) (primProgStdin p) []
  Right (collectPrimFeats p)

requiredPrimSituations : List (Situation PrimFeat)
requiredPrimSituations =
  [ Single PFInt, Single PFInt64, Single PFBits8, Single PFBits32, Single PFBits64
  , Single PFInteger, Single PFNat, Single PFDouble, Single PFChar, Single PFString
  ]

hasSignedArith : PrimProg -> Bool
hasSignedArith p = any isArith p.items
  where
    isArith : PrimItem -> Bool
    isArith (ItemInt SAdd _ _)   = True
    isArith (ItemInt SDiv _ _)   = True
    isArith (ItemInt64 SAdd _ _) = True
    isArith (ItemInt64 SDiv _ _) = True
    isArith _                    = False

hasMultiByteLen : PrimProg -> Bool
hasMultiByteLen p = any isMbLen p.items
  where
    isMbLen : PrimItem -> Bool
    isMbLen (ItemString SLen xs _) = any (\a => atomUtf8Bytes a > 1) xs
    isMbLen _                      = False

killWrongModelArith : Kill PrimProg
killWrongModelArith = MkKill
  "wrong-model-arith"
  "corrupting Int/Int64 arithmetic in the model must be caught against compiled native binaries"
  (\p =>
    if hasSignedArith p
      then checkMutant (evalPrimProg p) (evalPrimProgBadArith p) (emitPrimProg p) (primProgStdin p) []
      else Right ())

killWrongUtf8Len : Kill PrimProg
killWrongUtf8Len = MkKill
  "wrong-string-utf8-len"
  "counting UTF-8 bytes instead of Unicode scalars for String length must be caught against native runtime"
  (\p =>
    if hasMultiByteLen p
      then checkMutant (evalPrimProg p) (evalPrimProgBadUtf8Len p) (emitPrimProg p) (primProgStdin p) []
      else Right ())

public export
wholePrimitivesProperty : NamedProperty
wholePrimitivesProperty = named "whole-primitives" $ explore $ MkExploreSpec
  (Plain genPrimProg)
  requiredPrimSituations
  checkPrimProg
  show
  []
  [killWrongModelArith, killWrongUtf8Len]
  (MkBudget 10 10 (Just 12) (Bounded 60))

------------------------------------------------------------------------------
-- Property 2: ADTs, Wide Records, Closures, Recursion, TRMC & Perceus Reuse
------------------------------------------------------------------------------

collectAdtFeats : AdtProg -> List (Situation AdtFeat)
collectAdtFeats p = concatMap sceneFeats p.scenes
  where
    sceneFeats : AdtScene -> List (Situation AdtFeat)
    sceneFeats (SceneSumTree _ _)       = [Single AFSumTree]
    sceneFeats (SceneWideRec _ _ _ _)   = [Single AFWideRec]
    sceneFeats (SceneClosure _ _ Z)     = [Single AFClosureUnused]
    sceneFeats (SceneClosure _ _ (S _)) = [Single AFClosure]
    sceneFeats (SceneTRMCList _ _ False) = [Single AFTRMCMap]
    sceneFeats (SceneTRMCList _ _ True)  = [Single AFTRMCFilter]
    sceneFeats (SceneSharedUnique _ _ _) = [Single AFSharedUpdate, Single AFUniqueReuse]

checkAdtProg : AdtProg -> Either String (List (Situation AdtFeat))
checkAdtProg p = do
  verify3WayNative (evalAdtProg p) (emitAdtProg p) (show p.seedInput ++ "\n") []
  Right (collectAdtFeats p)

requiredAdtSituations : List (Situation AdtFeat)
requiredAdtSituations =
  [ Single AFSumTree, Single AFWideRec, Single AFClosure, Single AFClosureUnused
  , Single AFTRMCMap, Single AFTRMCFilter, Single AFSharedUpdate, Single AFUniqueReuse
  ]

hasCalledClosure : AdtProg -> Bool
hasCalledClosure p = any (\sc => case sc of SceneClosure _ _ (S _) => True; _ => False) p.scenes

killWrongAdtClosure : Kill AdtProg
killWrongAdtClosure = MkKill
  "wrong-adt-closure"
  "off-by-1 closure capture evaluation must be caught against compiled native binaries"
  (\p =>
    if hasCalledClosure p
      then checkMutant (evalAdtProg p) (evalAdtProgBadClosure p) (emitAdtProg p) (show p.seedInput ++ "\n") []
      else Right ())

public export
wholeAdtProperty : NamedProperty
wholeAdtProperty = named "whole-adt-closures-trmc" $ explore $ MkExploreSpec
  (Plain genAdtProg)
  requiredAdtSituations
  checkAdtProg
  show
  []
  [killWrongAdtClosure]
  (MkBudget 8 10 (Just 10) (Bounded 60))

------------------------------------------------------------------------------
-- Property 3: `Linear.ST` Randomized Mutation/Query Loops (`whole-linear-st`)
------------------------------------------------------------------------------

collectSTFeats : STProg -> List (Situation STFeat)
collectSTFeats p =
  let base = concatMap cmdFeats p.cmds
      pushes = length (filter isPush p.cmds)
      growF = if pushes >= 5 then [Single SFVecGrow] else []
  in base ++ growF
  where
    isPush : STCmd -> Bool
    isPush (CmdVecPush _)    = True
    isPush (CmdVecStrPush _) = True
    isPush _                 = False

    cmdFeats : STCmd -> List (Situation STFeat)
    cmdFeats (CmdRefWrite _)    = [Single SFRef]
    cmdFeats (CmdRefMod _)      = [Single SFRef]
    cmdFeats CmdRefRead         = [Single SFRef]
    cmdFeats (CmdArrWrite _ _)  = [Single SFArray]
    cmdFeats (CmdArrMod _ _)    = [Single SFArray]
    cmdFeats (CmdArrSwap _ _)   = [Single SFArray]
    cmdFeats (CmdArrRead _)     = [Single SFArray]
    cmdFeats (CmdArrStrWr _ _)  = [Single SFArrayStr]
    cmdFeats (CmdArrStrRd _)    = [Single SFArrayStr]
    cmdFeats (CmdVecPush _)     = [Single SFVec]
    cmdFeats CmdVecPop          = [Single SFVec]
    cmdFeats (CmdVecWrite _ _)  = [Single SFVec]
    cmdFeats (CmdVecRead _)     = [Single SFVec]
    cmdFeats CmdVecClear        = [Single SFVec]
    cmdFeats (CmdVecStrPush _)  = [Single SFVec]
    cmdFeats CmdVecStrPop       = [Single SFVec]
    cmdFeats (CmdTblInsert _ _) = [Single SFTable]
    cmdFeats (CmdTblDelete _)   = [Single SFTable]
    cmdFeats (CmdTblLookup _)   = [Single SFTable]
    cmdFeats (CmdTblMod _ _)    = [Single SFTable]
    cmdFeats CmdTblClear        = [Single SFTable]
    cmdFeats (CmdTblStrIns _ _) = [Single SFTable]
    cmdFeats (CmdTblStrDel _)   = [Single SFTable]
    cmdFeats (CmdBsSet _ _)     = [Single SFBitSet]
    cmdFeats (CmdBsClear _ _)   = [Single SFBitSet]
    cmdFeats (CmdBsTest _ _)    = [Single SFBitSet]
    cmdFeats CmdBsUnion         = [Single SFBitSetOps]
    cmdFeats CmdBsIntersect     = [Single SFBitSetOps]

checkSTProg : STProg -> Either String (List (Situation STFeat))
checkSTProg p = do
  verify3WayNative (evalSTProg p) (emitSTProg p) (show p.seedInput ++ "\n") ["idris-linear", "idris-array"]
  Right (collectSTFeats p)

requiredSTSituations : List (Situation STFeat)
requiredSTSituations =
  [ Single SFRef, Single SFArray, Single SFArrayStr, Single SFVec
  , Single SFVecGrow, Single SFTable, Single SFBitSet, Single SFBitSetOps
  ]

hasEffectiveArrWrite : STProg -> Bool
hasEffectiveArrWrite p = evalSTProg p /= evalSTProgBadArray p

killWrongSTArrayUpdate : Kill STProg
killWrongSTArrayUpdate = MkKill
  "wrong-starray-update"
  "dropping STArray updates must be caught against compiled native binaries"
  (\p =>
    if hasEffectiveArrWrite p
      then checkMutant (evalSTProg p) (evalSTProgBadArray p) (emitSTProg p) (show p.seedInput ++ "\n") ["idris-linear", "idris-array"]
      else Right ())

public export
wholeSTProperty : NamedProperty
wholeSTProperty = named "whole-linear-st" $ explore $ MkExploreSpec
  (Plain genSTProg)
  requiredSTSituations
  checkSTProg
  show
  []
  [killWrongSTArrayUpdate]
  (MkBudget 8 10 (Just 10) (Bounded 60))
