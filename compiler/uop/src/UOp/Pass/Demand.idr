-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Whole-program call observations and acyclic single-constructor newtype unboxing.
module UOp.Pass.Demand

import Data.DPair
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass
import public UOp.Pass.Carrier
import UOp.Pass.Defunc.Graph
import UOp.Pass.Layout
import UOp.Pass.StaticPromote
import UOp.Pass.STTables
import UOp.Pass.Tail.Loop
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

export
data DemandPlan : (0 imports : RustRegistry) -> Type where
  Measured : (p : Program PhPostDefunc imports) -> (d : Demands) ->
             (0 exact : demandProgram d = programModule p) ->
             LinkedProof PhPostDefunc imports (programModule p) -> DemandPlan imports
export plannedProgram : DemandPlan imports -> Program PhPostDefunc imports; plannedProgram (Measured p _ _ _) = p
export plannedDemands : DemandPlan imports -> Demands; plannedDemands (Measured _ d _ _) = d
export 0 plannedGraph : (r : DemandPlan imports) -> demandProgram (plannedDemands r) = programModule (plannedProgram r)
plannedGraph (Measured _ _ exact _) = exact
export plannedLink : (r : DemandPlan imports) -> LinkedProof PhPostDefunc imports (programModule (plannedProgram r))
plannedLink (Measured _ _ _ ok) = ok

0 afterPromotionOk : (p : Promotion imports input) -> LinkedProof PhPostArrays imports (demandProgram (observeCalls p.promoted))
afterPromotionOk p = replace {p = \m => LinkedProof PhPostArrays imports m} (sym (callsGraph p.promoted)) (promotionOk p)

export afterPromotion : Promotion imports input -> PromotedCalls imports
afterPromotion p = promotedCalls (observeCalls p.promoted) (afterPromotionOk p)

export 0 promotedGraph : (p : Promotion imports input) -> demandProgram (originalCalls (afterPromotion p)) = p.promoted
promotedGraph p = trans (promotedInput (observeCalls p.promoted) (afterPromotionOk p)) (callsGraph p.promoted)

export
discoverDemands : (0 src : Subject hw registry) -> (imports : RustRegistry) ->
                  {auto 0 same : registry = imports} -> (p : Program PhPostDefunc imports) ->
                  (linked : LinkedProof PhPostDefunc imports (programModule p)) ->
                  Either VerifyError (Change {a=DemandPlan imports} src Nothing Nothing PhPostDefunc PhPostDefunc
                    (programModule p) (\r => programModule (plannedProgram r)))
discoverDemands src imports {same=Refl} p0 linked =
  lower (observeCalls (programModule p0)) (callsGraph (programModule p0))
  where
    install : (m : UIRModule) -> (d : Demands) -> (0 before : LinkedProof PhPostDefunc imports m) ->
              (0 step : CarrierStep m (demandProgram d)) -> (opened : Either VerifyError (Program PhPostDefunc imports)) ->
              (0 exact : openProgram PhPostDefunc imports (demandProgram d) = opened) ->
              Either VerifyError (Change {a=DemandPlan imports} src Nothing Nothing PhPostDefunc PhPostDefunc
                m (\r => programModule (plannedProgram r)))
    install _ _ _ _ (Left e) _ = Left e
    install m d before step (Right p) exact = do
      ok <- linkProgram p
      let 0 sameGraph = openedGraph PhPostDefunc imports (demandProgram d) exact
      Right (Pass.Revised (Measured p d (sym sameGraph) ok)
            (recordStep (CarrierImage before ok (replace {p=CarrierStep m} (sym sameGraph) step))))

    lower : (d : Demands) -> (0 exact : demandProgram d = programModule p0) ->
            Either VerifyError (Change {a=DemandPlan imports} src Nothing Nothing PhPostDefunc PhPostDefunc
              (programModule p0) (\r => programModule (plannedProgram r)))
    lower d exact = do
      Just (Element out step) <- exposeCarriers d
        | Nothing => Right (Pass.Revised (Measured p0 d exact linked) (unchanged linked))
      install (programModule p0) out linked (replace {p = \m => CarrierStep m (demandProgram out)} exact step)
        (openProgram PhPostDefunc imports (demandProgram out)) Refl
