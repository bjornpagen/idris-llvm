module Main

import Data.List1
import UOp.Arena
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Module
import UOp.Op
import UOp.RustAbi
import UOp.Types

%default total

tailGraph : String -> FnId -> FnId -> FnGraph
tailGraph name fn callee = MkFnGraph fn name TUnit 0
  [(mkTermNode 0 0 [] (InstTailCall callee Nothing)).node]
  [MkRegionNode 0 Nothing RgnFnBody [] [] [] 0]

twoCalls : FnGraph
twoCalls = MkFnGraph 0 "a" TUnit 0
  [allocatedNode 0 TUnit 0 [] (InstCall 8 Nothing),
   (mkTermNode 1 0 [] (InstTailCall 9 Nothing)).node]
  [MkRegionNode 0 Nothing RgnFnBody [] [] [0] 1]

outcome : Either VerifyError a -> String
outcome (Left e) = show e
outcome (Right _) = "accepted"

-- Cross-check the two interfaces, including which boundary refused.
observe : String -> Phase -> UIRModule -> String
observe name ph m =
  let whole = outcome (checkLinked ph noImports m)
      (stage, message) = case openProgram ph noImports m of
        Left e => ("open", show e)
        Right p => ("link", outcome (linkProgram p))
  in name ++ "\t" ++ stage ++ "\t" ++ message ++
       (if message == whole then "" else "\tcheckLinked returned " ++ whole)

subject : List1 FnId -> Nat -> List FnGraph -> UIRModule
subject roots end fs = MkUIRModule roots (boundAt end) [] [] fs

post : String -> List1 FnId -> Nat -> List FnGraph -> String
post name roots end fs = observe name PhPostDefunc (subject roots end fs)

-- Drop the original row and append the complete replacement list. The
-- added suffix must report the same first error as full admission.
appendRows : FnGraph -> String -> List FnGraph -> String
appendRows old name fs =
  let whole = outcome (checkLinked PhPostDefunc noImports (subject (0 ::: []) 2 fs))
  in case checkLinked PhPostDefunc noImports (MkUIRModule (0 ::: []) (boundAt 1) [] [] [old]) of
    Left e => name ++ "\tseed\t" ++ show e
    Right ok =>
      let delta = outcome (checkModuleDelta (UpgradeRefl PhPostDefunc) noImports
                    (MkUIRModule (0 ::: []) (boundAt 1) [] [] [old]) ok
                    (0 ::: []) (boundAt 2) fs (DeltaDrop DeltaAdd))
      in name ++ "\tappend\t" ++ delta ++
           (if delta == whole then "" else "\tcheckLinked returned " ++ whole)

panel : FnGraph -> FnGraph -> FnGraph -> List String
panel a b x =
  let collision = { fnName := "a" } b
      broken = { regions := [] } collision
      wrong = { retTy := TBool } broken
      invalid = { regions := [] } x
      oddReturn = { retTy := TSum 99 } invalid
      seed = tailGraph "seed" 0 0
      family = MkUIRModule (0 ::: []) (boundAt 2) [] [MkClosSig [] TUnit] [a,b]
      malformed = MkUIRModule (2 ::: []) (boundAt 1) [(0, [[TSum 99]])] [] [x,x,broken]
  in [ post "accepted" (0 ::: []) 2 [a,b]
     , observe "closure pre" PhPreDefunc family
     , observe "closure post" PhPostDefunc family
     , observe "residual before declaration" PhPostDefunc
         ({ closures := [MkClosSig [] TUnit] } malformed)
     , observe "declaration before bound" PhPostDefunc malformed
     , post "bound before duplicate" (2 ::: []) 1 [x,x,broken]
     , post "duplicate before root" (2 ::: []) 2 [x,x,broken]
     , post "missing root before duplicate root" (2 ::: [0,0]) 2 [x,broken]
     , post "duplicate root before missing root" (0 ::: [0,2]) 2 [x,broken]
     , post "return before schedule" (0 ::: []) 2 [oddReturn,broken]
     , post "schedule before own call" (0 ::: []) 2 [invalid,broken]
     , post "call before later body" (0 ::: []) 2 [x,broken]
     , post "signature before later body" (0 ::: []) 2 [a,wrong]
     , post "first call before tail" (0 ::: []) 2 [twoCalls,broken]
     , post "bad body before label" (0 ::: []) 2 [a,broken]
     , post "duplicate label" (0 ::: []) 2 [a,collision]
     , appendRows seed "append accepted" [a,b]
     , appendRows seed "append first call" [twoCalls,broken]
     , appendRows seed "append signature" [a,wrong]
     , appendRows seed "append body" [a,broken]
     , appendRows seed "append label" [a,collision]
     ]

main : IO ()
main = traverse_ putStrLn (panel (tailGraph "a" 0 1) (tailGraph "b" 1 1) (tailGraph "a" 0 9))
