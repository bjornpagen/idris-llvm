-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Sweep.Definitions

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.DPair
import Decidable.Equality
import UOp.Arena
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Bits
import UOp.ExtSym

%hide UOp.Arena.before
%default total

public export
data EraseReason
  = EraseDeadPure
  | EraseProjectedCon
  | EraseFoldedProj
  | EraseDroppedFormal
  | EraseLoweredOp

public export
Eq EraseReason where
  EraseDeadPure == EraseDeadPure = True
  EraseProjectedCon == EraseProjectedCon = True
  EraseFoldedProj == EraseFoldedProj = True
  EraseDroppedFormal == EraseDroppedFormal = True
  EraseLoweredOp == EraseLoweredOp = True
  _ == _ = False

public export
data IntroReason = IntroWorker | IntroRewrite | IntroPhysical

public export
Eq IntroReason where
  IntroWorker == IntroWorker = True
  IntroRewrite == IntroRewrite = True
  IntroPhysical == IntroPhysical = True
  _ == _ = False

public export
data DefIn : (0 fg : FnGraph) -> (0 u : UOpId) -> Type where
  InFormal : (0 r : RegionNode) -> (0 rIn : Elem r fg.regions) ->
             (0 a : BlockArg) -> (0 aIn : Elem a r.args) -> (0 eq : a.argId = u) -> DefIn fg u
  InNode   : (0 nd : UOpNode) -> (0 nIn : Elem nd fg.nodes) -> (0 eq : nd.nodeId = u) -> DefIn fg u

public export
record DefSite (0 fg : FnGraph) where
  constructor MkDefSite
  id : UOpId
  0 evidence : DefIn fg id

public export
data SiteOutcome : (0 after : FnGraph) -> Type where
  Survives : DefSite after -> SiteOutcome after
  Erased   : EraseReason -> SiteOutcome after

public export
0 FateOut : FnGraph -> Type
FateOut after = List1 (SiteOutcome after)

public export
data Endpoint
  = KeptNode UOpId
  | KeptFormal RegionId UOpId
  | Lost EraseReason

public export
Eq Endpoint where
  KeptNode a == KeptNode b = a == b
  KeptFormal r1 a == KeptFormal r2 b = r1 == r2 && a == b
  Lost e1 == Lost e2 = e1 == e2
  _ == _ = False

public export
0 siteEndpoint : SiteOutcome after -> Endpoint
siteEndpoint (Erased r) = Lost r
siteEndpoint (Survives (MkDefSite u (InNode _ _ _))) = KeptNode u
siteEndpoint (Survives (MkDefSite u (InFormal r _ _ _ _))) = KeptFormal r.rgnId u

public export
concatL1Go : List1 a -> List (List1 a) -> List1 a
concatL1Go xs [] = xs
concatL1Go (x ::: xs) (y :: ys) =
  let zs = concatL1Go y ys
  in x ::: (xs ++ forget zs)

public export
concatL1 : List1 (List1 a) -> List1 a
concatL1 (x ::: xs) = concatL1Go x xs

public export
concatMapL1 : (a -> List1 b) -> List1 a -> List1 b
concatMapL1 f xs = concatL1 (map f xs)

public export
0 headFate : {0 x, u, v, t : UOpId} -> {0 r : RegionId} -> {0 args : List BlockArg} ->
             {0 con, field, ret : UOpNode} ->
             (w : UOpId) ->
             DefIn (MkFnGraph fn fnm TBool r [con, field, ret] [MkRegionNode r Nothing RgnFnBody args [] [u, v] t]) w ->
             FateOut (MkFnGraph fn fnm TBool r [(mkTermNode t r [x] InstReturn).node] [MkRegionNode r Nothing RgnFnBody args [] [] t])
headFate w (InFormal _ Here a aIn eq) =
  singleton (Survives (MkDefSite w (InFormal _ Here a aIn eq)))
headFate _ (InNode _ Here _) = singleton (Erased EraseProjectedCon)
headFate _ (InNode _ (There Here) _) = singleton (Erased EraseFoldedProj)
headFate _ (InNode _ (There (There Here)) _) =
  singleton (Survives (MkDefSite t (InNode (mkTermNode t r [x] InstReturn).node Here Refl)))

public export
findDefBy : (key : a -> UOpId) -> (u : UOpId) -> (xs : List a) ->
            Maybe (x : a ** (Elem x xs, key x = u))
findDefBy _ _ [] = Nothing
findDefBy key u (x :: rest) = case decEq (key x) u of
  Yes eq => Just (x ** (Here, eq))
  No _ => map (\(y ** (el, eq)) => (y ** (There el, eq))) (findDefBy key u rest)

public export
findDefInRgn : (u : UOpId) -> (rs : List RegionNode) ->
               Maybe (r : RegionNode ** a : BlockArg ** (Elem r rs, Elem a r.args, a.argId = u))
findDefInRgn _ [] = Nothing
findDefInRgn u (r :: rest) = case findDefBy (.argId) u r.args of
  Just (a ** (aIn, eq)) => Just (r ** a ** (Here, aIn, eq))
  Nothing => map (\(r' ** a ** (rIn, aIn, eq)) => (r' ** a ** (There rIn, aIn, eq))) (findDefInRgn u rest)

public export
findDefIn : (fg : FnGraph) -> (u : UOpId) -> Maybe (DefIn fg u)
findDefIn fg u = case findDefBy (.nodeId) u fg.nodes of
  Just (nd ** (el, eq)) => Just (InNode nd el eq)
  Nothing => map (\(r ** a ** (rIn, aIn, eq)) => InFormal r rIn a aIn eq) (findDefInRgn u fg.regions)
