-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scoped hash-consing and allocation of nodes and regions.
module UOp.Arena.Builder

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import public UOp.Arena.Graph
import UOp.Bits
import UOp.Literal
import UOp.Op
import UOp.Types

%default total

-- Typed scoped hash-consing table (zero String keys, exact IEEE-754 float bits)

public export
data PureKey : Type where
  PKConst      : ConstVal -> PureKey
  PKAlu        : (op : AluOp) -> Ty -> (xs : List UOpId) ->
                 {auto 0 size : aluArity op = length xs} -> PureKey
  PKCast       : (op : CastOp) -> (ty : Ty) -> UOpId ->
                 {auto 0 scalar : scalarCast op ty = True} -> PureKey
  PKWhere      : (ty : Ty) -> UOpId -> UOpId -> UOpId ->
                 {auto 0 scalar : isManagedTy ty = False} -> PureKey

public export
Eq PureKey where
  PKConst a == PKConst b = a == b
  PKAlu o1 t1 s1 == PKAlu o2 t2 s2 = o1 == o2 && t1 == t2 && s1 == s2
  PKCast c1 t1 u1 == PKCast c2 t2 u2 = c1 == c2 && t1 == t2 && u1 == u2
  PKWhere t1 c1 a1 b1 == PKWhere t2 c2 a2 b2 = t1 == t2 && c1 == c2 && a1 == a2 && b1 == b2
  _ == _ = False

export cmpTy : Ty -> Ty -> Ordering
cmpTyList : List Ty -> List Ty -> Ordering

cmpTy (TInt w1 s1)    (TInt w2 s2)    = compare (widthCode w1) (widthCode w2) <+> compare (signedCode s1) (signedCode s2)
cmpTy (TSum x)        (TSum y)        = compare x y
cmpTy (TProd xs)      (TProd ys)      = cmpTyList xs ys
cmpTy (TArray r1 t1)  (TArray r2 t2)  = compare r1 r2 <+> cmpTy t1 t2
cmpTy (TLArray r1 t1) (TLArray r2 t2) = compare r1 r2 <+> cmpTy t1 t2
cmpTy (TIORef t1)     (TIORef t2)     = cmpTy t1 t2
cmpTy (TIOArray t1)   (TIOArray t2)   = cmpTy t1 t2
cmpTy (TClosure x)    (TClosure y)    = compare x y
cmpTy (TMemo t1)      (TMemo t2)      = cmpTy t1 t2
cmpTy (THolePtr t1)   (THolePtr t2)   = cmpTy t1 t2
cmpTy (TPacked4 p1)   (TPacked4 p2)   = compare (packed4Code p1) (packed4Code p2)
cmpTy (TVec n1 t1)    (TVec n2 t2)    = compare n1 n2 <+> cmpTy t1 t2
cmpTy (TFin b1)       (TFin b2)       = compare b1 b2
cmpTy a               b               = compare (tyTag a) (tyTag b)

cmpTyList []        []        = EQ
cmpTyList []        (_ :: _)  = LT
cmpTyList (_ :: _)  []        = GT
cmpTyList (x :: xs) (y :: ys) = cmpTy x y <+> cmpTyList xs ys

cmpAluOp : AluOp -> AluOp -> Ordering
cmpAluOp (AluLop3 x) (AluLop3 y) = compare x y
cmpAluOp a b = compare (aluOpCode a) (aluOpCode b)

pureKeyTag : PureKey -> Bits8
pureKeyTag (PKConst _)       = 0
pureKeyTag (PKAlu _ _ _)     = 1
pureKeyTag (PKCast _ _ _)    = 2
pureKeyTag (PKWhere _ _ _ _) = 3

public export
Ord PureKey where
  compare a b = case compare (pureKeyTag a) (pureKeyTag b) of
    EQ => case (a, b) of
      (PKConst x, PKConst y) => compare x y
      (PKAlu o1 t1 s1, PKAlu o2 t2 s2) => cmpAluOp o1 o2 <+> cmpTy t1 t2 <+> compare s1 s2
      (PKCast c1 t1 u1, PKCast c2 t2 u2) => compare (castOpCode c1) (castOpCode c2) <+> cmpTy t1 t2 <+> compare u1 u2
      (PKWhere t1 c1 a1 b1, PKWhere t2 c2 a2 b2) => cmpTy t1 t2 <+> compare c1 c2 <+> compare a1 a2 <+> compare b1 b2
      _ => EQ
    ord => ord

public export
recipeNode : UOpId -> RegionId -> PureKey -> UOpNode
recipeNode u r (PKConst c) = allocatedNode u (constTy c) r [] (InstConst c)
recipeNode u r (PKAlu op t xs {size}) = allocatedNode u t r xs (InstAlu op) {arity = size}
recipeNode u r (PKCast op t x) = allocatedNode u t r [x] (InstCast op)
recipeNode u r (PKWhere t c a b) = allocatedNode u t r [c,a,b] InstWhere

public export
ScopedTable : Type
ScopedTable = List (SM.SortedMap PureKey UOpId)

public export
emptyScopes : ScopedTable
emptyScopes = []

public export
lookupScope : PureKey -> ScopedTable -> Maybe UOpId
lookupScope _ [] = Nothing
lookupScope k (layer :: rest) =
  case SM.lookup k layer of
    Just u  => Just u
    Nothing => lookupScope k rest

public export
insertScope : PureKey -> UOpId -> ScopedTable -> ScopedTable
insertScope k u [] = [SM.singleton k u]
insertScope k u (layer :: rest) = SM.insert k u layer :: rest

public export
pushScope : ScopedTable -> ScopedTable
pushScope st = SM.empty :: st

public export
popScope : ScopedTable -> ScopedTable
popScope [] = []
popScope (_ :: rest) = rest

-- Total Arena Lowering Builder (sealed constructor; inspectable via erased lemmas)

export
data BuildState : Type where
  MkBuildState : (nodeEnd : Bound Definitions) -> (rgnEnd : Bound Regions) ->
                 (nodesRev : List UOpNode) -> (rgnsRev : List RegionNode) ->
                 (scopes : ScopedTable) -> BuildState

namespace BuildState
  public export
  (.nextNode) : BuildState -> UOpId
  (.nextNode) (MkBuildState nn _ _ _ _) = fst (allot nn)

  public export
  (.nextRgn) : BuildState -> RegionId
  (.nextRgn) (MkBuildState _ nr _ _ _) = fst (allot nr)

  public export
  (.nodesRev) : BuildState -> List UOpNode
  (.nodesRev) (MkBuildState _ _ ns _ _) = ns

  public export
  (.rgnsRev) : BuildState -> List RegionNode
  (.rgnsRev) (MkBuildState _ _ _ rs _) = rs

  public export
  (.scopes) : BuildState -> ScopedTable
  (.scopes) (MkBuildState _ _ _ _ sc) = sc

||| The region of a function body is the first to be numbered.
public export
rootId : RegionId
rootId = fst (allot emptyBound)

public export
initBuild : BuildState
initBuild = MkBuildState emptyBound emptyBound [] [] emptyScopes

public export
bumpNextNode : BuildState -> BuildState
bumpNextNode (MkBuildState nn nr ns rs sc) = MkBuildState (snd (allot nn)) nr ns rs sc

public export
enterRegionWithScopes : ScopedTable -> BuildState -> BuildState
enterRegionWithScopes sc' (MkBuildState nn nr ns rs _) = MkBuildState nn (snd (allot nr)) ns rs sc'

public export
finishRegionWithScopes : ScopedTable -> RegionNode -> BuildState -> BuildState
finishRegionWithScopes sc' rn (MkBuildState nn nr ns rs _) = MkBuildState nn nr ns (rn :: rs) sc'

public export
enterRegionState : BuildState -> BuildState
enterRegionState st = enterRegionWithScopes (pushScope st.scopes) st

||| Enter an isolated child region (`RgnLambda`, `RgnMemo`, `RgnUpdateBody`),
||| resetting hash-cons scopes to `emptyScopes` so pure nodes inside the
||| isolated body can never reuse an outer region's `UOpId`.
public export
enterIsolatedRegionState : BuildState -> BuildState
enterIsolatedRegionState st = enterRegionWithScopes emptyScopes st

public export
finishRegionState : RegionNode -> BuildState -> BuildState
finishRegionState rn st = finishRegionWithScopes (popScope st.scopes) rn st

public export
finishRegionRestoreScopes : ScopedTable -> RegionNode -> BuildState -> BuildState
finishRegionRestoreScopes sc rn st = finishRegionWithScopes sc rn st

public export
allocNode : Ty -> RegionId -> (ss : List UOpId) -> (ins : Instruction) ->
            {auto 0 arity : Fits ins ss} -> BuildState -> (UOpId, BuildState)
allocNode t r ss ins {arity} (MkBuildState nn nr ns rs sc) =
  let (u, end) = allot nn in (u, MkBuildState end nr (allocatedNode u t r ss ins {arity} :: ns) rs sc)

export
emitConsed : RegionId -> PureKey -> BuildState -> (UOpId, Bool, BuildState)
emitConsed r key st@(MkBuildState nn nr ns rs sc) = case lookupScope key sc of
  Just hit => (hit, False, st)
  Nothing =>
    let (u, end) = allot nn in (u, False, MkBuildState end nr (recipeNode u r key :: ns) rs (insertScope key u sc))

-- Erased observation lemmas for sealed `BuildState` steps (zero access to `MkBuildState`).
public export
0 recipeState : RegionId -> PureKey -> BuildState -> BuildState
recipeState r k st = snd (snd (emitConsed r k st))

export
0 isolatedRegionScopesEmpty : (st : BuildState) -> (enterIsolatedRegionState st).scopes = UOp.Arena.Builder.emptyScopes
isolatedRegionScopesEmpty (MkBuildState _ _ _ _ _) = Refl

export
0 bumpNextNodeEq : (st : BuildState) ->
                   ((bumpNextNode st).nextNode.ordinal = S st.nextNode.ordinal,
                    (bumpNextNode st).nextRgn = st.nextRgn,
                    (bumpNextNode st).nodesRev = st.nodesRev,
                    (bumpNextNode st).rgnsRev = st.rgnsRev,
                    (bumpNextNode st).scopes = st.scopes)
bumpNextNodeEq (MkBuildState _ _ _ _ _) = (Refl, Refl, Refl, Refl, Refl)

export
0 allocNodeEq : (t : Ty) -> (r : RegionId) -> (ss : List UOpId) -> (ins : Instruction) ->
                {auto 0 arity : Fits ins ss} -> (st : BuildState) ->
                (fst (allocNode t r ss ins {arity} st) = st.nextNode,
                 (snd (allocNode t r ss ins {arity} st)).nextNode.ordinal = S st.nextNode.ordinal,
                 (snd (allocNode t r ss ins {arity} st)).nextRgn = st.nextRgn,
                 (snd (allocNode t r ss ins {arity} st)).nodesRev = allocatedNode st.nextNode t r ss ins {arity} :: st.nodesRev,
                 (snd (allocNode t r ss ins {arity} st)).rgnsRev = st.rgnsRev,
                 (snd (allocNode t r ss ins {arity} st)).scopes = st.scopes)
allocNodeEq _ _ _ _ (MkBuildState _ _ _ _ _) = (Refl, Refl, Refl, Refl, Refl, Refl)

export
0 enterRegionWithEq : (sc' : ScopedTable) -> (st : BuildState) ->
                      ((enterRegionWithScopes sc' st).nextNode = st.nextNode,
                       (enterRegionWithScopes sc' st).nextRgn.ordinal = S st.nextRgn.ordinal,
                       (enterRegionWithScopes sc' st).nodesRev = st.nodesRev,
                       (enterRegionWithScopes sc' st).rgnsRev = st.rgnsRev,
                       (enterRegionWithScopes sc' st).scopes = sc')
enterRegionWithEq _ (MkBuildState _ _ _ _ _) = (Refl, Refl, Refl, Refl, Refl)

export
0 initBuildNextRgn : UOp.Arena.Builder.initBuild.nextRgn = UOp.Arena.Builder.rootId
initBuildNextRgn = Refl

export
0 initBuildRgns : UOp.Arena.Builder.initBuild.rgnsRev = []
initBuildRgns = Refl

export
0 enterRegionNextRgn : (sc' : ScopedTable) -> (st : BuildState) ->
                       (enterRegionWithScopes sc' st).nextRgn.ordinal = S st.nextRgn.ordinal
enterRegionNextRgn _ (MkBuildState _ _ _ _ _) = Refl

export
0 enterRegionRgns : (sc' : ScopedTable) -> (st : BuildState) ->
                    (enterRegionWithScopes sc' st).rgnsRev = st.rgnsRev
enterRegionRgns _ (MkBuildState _ _ _ _ _) = Refl

export
0 finishRegionRgns : (sc' : ScopedTable) -> (rn : RegionNode) -> (st : BuildState) ->
                     (finishRegionWithScopes sc' rn st).rgnsRev = rn :: st.rgnsRev
finishRegionRgns _ _ (MkBuildState _ _ _ _ _) = Refl

export
0 finishRegionWithEq : (sc' : ScopedTable) -> (rn : RegionNode) -> (st : BuildState) ->
                       ((finishRegionWithScopes sc' rn st).nextNode = st.nextNode,
                        (finishRegionWithScopes sc' rn st).nextRgn = st.nextRgn,
                        (finishRegionWithScopes sc' rn st).nodesRev = st.nodesRev,
                        (finishRegionWithScopes sc' rn st).rgnsRev = rn :: st.rgnsRev,
                        (finishRegionWithScopes sc' rn st).scopes = sc')
finishRegionWithEq _ _ (MkBuildState _ _ _ _ _) = (Refl, Refl, Refl, Refl, Refl)

export
0 onRecipeState : (r : RegionId) -> (k : PureKey) -> (st : BuildState) ->
                  (p : BuildState -> Type) -> p st ->
                  ((st1 : BuildState) ->
                    st1.nextNode.ordinal = S st.nextNode.ordinal ->
                    st1.nextRgn = st.nextRgn ->
                    st1.nodesRev = recipeNode st.nextNode r k :: st.nodesRev ->
                    st1.rgnsRev = st.rgnsRev ->
                    st1.scopes = insertScope k st.nextNode st.scopes ->
                    p st1) ->
                  p (recipeState r k st)
onRecipeState r k (MkBuildState nn nr ns rs sc) p hit miss with (lookupScope k sc)
  _ | Just _ = hit
  _ | Nothing = miss (MkBuildState (snd (allot nn)) nr (recipeNode (fst (allot nn)) r k :: ns) rs (insertScope k (fst (allot nn)) sc)) Refl Refl Refl Refl Refl
