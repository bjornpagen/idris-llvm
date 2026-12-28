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
import UOp.Pass.DefuncGraph
import UOp.Pass.Layout
import UOp.Pass.StaticPromote
import UOp.Pass.STTables
import UOp.Pass.TailLoop
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

public export
record CallScope (0 s : Type) where
  constructor Indexed
  nodes : STMap UOpId s UOpNode
  uses : STIdTable UOpId s Nat

export indexScope : FnGraph -> ST s (CallScope s)
indexScope f = pure (Indexed !(loadNodeTblST f.nodes) !(countNodeUsesTableST (definitionCapacity f) f.nodes))

export visitCalls : CallScope s -> FnGraph -> (UOpNode -> List UOpId -> ST s ()) -> ST s ()
visitCalls scope f act = forEachST f.regions (\r => scan (r.term :: reverse r.stmts))
  where
    scan : List UOpId -> ST s ()
    scan [] = pure ()
    scan (u :: rest) = whenJustST !(lookupST scope.nodes u) (\n => whenST (isCallNode n) (act n rest)) >> scan rest

export singleProducer : CallScope s -> UOpNode -> UOpId -> ST s (Maybe (UOpNode, FnId))
singleProducer scope site u = do
  Just first <- lookupST scope.nodes u | Nothing => pure Nothing
  InstCall fn <- pure first.instr | _ => pure Nothing
  Just 1 <- readIdTable scope.uses u | _ => pure Nothing
  pure (if first.home == site.home then Just (first, fn) else Nothing)

public export
record CallEdits (0 s : Type) where
  constructor Revisions
  changes : STMap UOpId s UOpNode
  removed : STSet UOpId s
  changed : STRef s Bool

export callEdits : FnGraph -> ST s (CallEdits s)
callEdits f = let cap = definitionCapacity f in pure (Revisions !(newSTTable cap) !(newSTBitSet cap) !(newSTRef False))

export replaceCall : CallEdits s -> UOpNode -> ST s ()
replaceCall edits n = insertST edits.changes n.nodeId n >> writeSTRef edits.changed True

export editedCalls : CallEdits s -> FnGraph -> ST s (Maybe FnGraph)
editedCalls edits f = do
  True <- readSTRef edits.changed | False => pure Nothing
  let keep = \u => map not (testBitST edits.removed u)
  ns <- foldListST (\acc, n => ifST !(keep n.nodeId) (pure (!(lookupNatMapOr edits.changes n.nodeId n) :: acc)) (pure acc)) [] f.nodes
  rs <- mapListST (\r => map (retainBindings r) (filterListST keep r.stmts)) f.regions
  pure (Just ({ nodes := reverse ns, regions := rs } f))

export
data DemandPlan : (0 imports : RustRegistry) -> Type where
  Measured : (p : Program PhPostDefunc imports) -> (d : Demands) ->
             (0 exact : demandProgram d = programModule p) -> DemandPlan imports
export plannedProgram : DemandPlan imports -> Program PhPostDefunc imports; plannedProgram (Measured p _ _) = p
export plannedDemands : DemandPlan imports -> Demands; plannedDemands (Measured _ d _) = d
export 0 plannedGraph : (r : DemandPlan imports) -> demandProgram (plannedDemands r) = programModule (plannedProgram r)
plannedGraph (Measured _ _ exact) = exact

export
data PromotedCalls : (0 imports : RustRegistry) -> Type where
  FromPromotion : (d : Demands) -> (0 ok : LinkedProof PhPostArrays imports (demandProgram d)) -> PromotedCalls imports
export afterPromotion : Promotion imports input -> PromotedCalls imports
afterPromotion p = FromPromotion (observeCalls p.promoted)
  (replace {p = \m => LinkedProof PhPostArrays imports m} (sym (callsGraph p.promoted)) (promotionOk p))
export originalCalls : PromotedCalls imports -> Demands; originalCalls (FromPromotion d _) = d
export 0 promotedGraph : (p : Promotion imports input) -> demandProgram (originalCalls (afterPromotion p)) = p.promoted
promotedGraph p = callsGraph p.promoted

export
0 promotedCallsOk : (c : PromotedCalls imports) -> LinkedProof PhPostArrays imports (demandProgram (originalCalls c))
promotedCallsOk (FromPromotion _ ok) = ok

export immutableValuesST : UIRModule -> ST s (Ty -> Bool)
immutableValuesST m = do
  let reuseDeps = \sm => inspectSum (FirstOrder SharedCall) (\sid, ids => Just (sid :: ids)) sm []
  good <- filterListST !(closedSumsST reuseDeps (moduleTypeEnvOf m) []) (map fst m.sums)
  let keys = ranks id good
  pure (\t => isJust (inspectTy (FirstOrder SharedCall) (\sid, _ => () <$ lookupKey sid keys) t ()))

export safeBuiltin : BuiltinSym -> Bool
safeBuiltin b = canEliminate (builtinExtSym b).effects && elem b
  [ SymBigAdd, SymBigSub, SymBigMul, SymBigNeg, SymBigAnd, SymBigOr, SymBigXor, SymBigCmp
  , SymBigPred, SymNatFromBig, SymBigFromIntS, SymBigFromIntU, SymBigToInt, SymBigToDouble
  , SymBigFromStr, SymSmallWord, SymStrLength, SymStrBytesLength, SymStrScalarBytes, SymStrCmp
  , SymStrConcat, SymStrReverse, SymStrToInt, SymStrToDouble ]

export
discoverDemands : (0 src : SourceGraph hw registry) -> (imports : RustRegistry) ->
                  {auto 0 same : registry = imports} -> (FnId -> String) -> (p : Program PhPostDefunc imports) ->
                  (0 linked : LinkedProof PhPostDefunc imports (programModule p)) ->
                  Either VerifyError (Change {a=DemandPlan imports} src Nothing Nothing PhPostDefunc PhPostDefunc
                    (programModule p) (\r => programModule (plannedProgram r)))
discoverDemands src imports {same=Refl} _ p0 linked =
  lower (observeCalls (programModule p0)) (callsGraph (programModule p0))
  where
    install : (m, out : UIRModule) -> (0 before : LinkedProof PhPostDefunc imports m) ->
              (0 step : CarrierStep m out) -> (opened : Either VerifyError (Program PhPostDefunc imports)) ->
              (0 exact : openProgram PhPostDefunc imports out = opened) ->
              Either VerifyError (Change {a=DemandPlan imports} src Nothing Nothing PhPostDefunc PhPostDefunc
                m (\r => programModule (plannedProgram r)))
    install _ _ _ _ (Left e) _ = Left e
    install m out before step (Right p) exact = do
      ok <- linkProgram p
      let 0 sameGraph = openedGraph PhPostDefunc imports out exact
      Right (Pass.Revised (Measured p (observeCalls (programModule p)) (callsGraph (programModule p)))
            (carrierRevision before ok (replace {p=CarrierStep m} (sym sameGraph) step)))

    lower : (d : Demands) -> (0 exact : demandProgram d = programModule p0) ->
            Either VerifyError (Change {a=DemandPlan imports} src Nothing Nothing PhPostDefunc PhPostDefunc
              (programModule p0) (\r => programModule (plannedProgram r)))
    lower d exact = do
      Just (Element out step) <- exposeCarriers d
        | Nothing => Right (Pass.Revised (Measured p0 d exact) (unchanged linked))
      install (programModule p0) out linked (replace {p = \m => CarrierStep m out} exact step)
        (openProgram PhPostDefunc imports out) Refl
