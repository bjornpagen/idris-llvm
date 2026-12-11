-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scope-indexed lexical environment, capture remapping, and runtime abstraction.
module Front.Lower.Env

import Algebra
import Core.Context
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Scoped
import Core.Primitives.Names
import Core.TT
import Core.TT.Binder
import Core.TT.Term
import Core.TT.Term.Subst
import Data.List
import Data.Maybe
import public Front.Lower.Unify
import Libraries.Data.List.SizeOf
import UOp.Arena
import UOp.Types

%default total

||| Lexical binding separating runtime UOp SSA values from compile-time terms.
public export
data LocalVal : Type where
  VRuntime   : UOpId -> Ty -> List Bool -> LocalVal
  VStatic    : ClosedTerm -> LocalVal
  VStaticCap : ClosedTerm -> List (UOpId, Ty) -> LocalVal
  VRefined   : UOpId -> Ty -> ClosedTerm -> LocalVal
  VErased    : LocalVal

public export
vRt : UOpId -> Ty -> LocalVal
vRt u t = VRuntime u t []

public export
rtValOf : LocalVal -> Maybe (UOpId, Ty)
rtValOf (VRuntime u t _) = Just (u, t)
rtValOf (VRefined u t _) = Just (u, t)
rtValOf _                = Nothing

||| Length- and scope-indexed lexical environment matching `Term vars`.
public export
data LocalEnv : Scope -> Type where
  LNil  : LocalEnv []
  LCons : LocalVal -> LocalEnv vars -> LocalEnv (x :: vars)

public export
lookupLocal : (idx : Nat) -> LocalEnv vars -> (0 p : IsVar nm idx vars) -> LocalVal
lookupLocal Z     (LCons v _)  First     = v
lookupLocal (S k) (LCons _ vs) (Later p) = lookupLocal k vs p

public export
envSize : LocalEnv vars -> SizeOf vars
envSize LNil         = zero
envSize (LCons _ vs) = suc (envSize vs)

toRefEnv : FC -> Nat -> LocalEnv vars -> SubstEnv vars []
toRefEnv _ _ LNil         = []
toRefEnv fc i (LCons _ vs) = Ref fc Bound (MN (known Kx) (cast i)) :: toRefEnv fc (S i) vs

||| Close a scoped term by replacing every local `i` with `Ref Bound (MN Kx i)`
||| so `normaliseTypeTerm` can reduce open type expressions.
public export
closeWithIndexRefs : {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars -> ClosedTerm
closeWithIndexRefs fc lenv tm = substs (envSize lenv) (toRefEnv fc 0 lenv) (ownScope tm)

toSubstEnv : LocalEnv vars -> SubstEnv vars []
toSubstEnv LNil = []
toSubstEnv (LCons (VStatic tm) vs)      = tm :: toSubstEnv vs
toSubstEnv (LCons (VRefined _ _ tm) vs) = tm :: toSubstEnv vs
toSubstEnv (LCons _ vs)                 = Erased EmptyFC Placeholder :: toSubstEnv vs

||| Close a scoped term by substituting every `VStatic`/`VRefined` binding in `lenv`.
public export
substStaticEnv : {0 vars : Scope} -> LocalEnv vars -> Term vars -> ClosedTerm
substStaticEnv lenv tm = substs (envSize lenv) (toSubstEnv lenv) (ownScope tm)

||| Weaken a closed term into the scope of `lenv`.
public export
weakenClosed : {0 vars : Scope} -> LocalEnv vars -> ClosedTerm -> Term vars
weakenClosed lenv tm = replace {p = Term} (appendNilRightNeutral vars) (weakenNs (envSize lenv) tm)

public export
prependLocals : (args : Scope) -> List LocalVal -> LocalEnv vars ->
                LocalEnv (Scope.addInner vars args)
prependLocals []        _         rest = rest
prependLocals (_ :: ns) (v :: vs) rest = LCons v (prependLocals ns vs rest)
prependLocals (_ :: ns) []        rest = LCons VErased (prependLocals ns [] rest)

public export
collectRuntimeVars : LocalEnv vars -> List (Nat, UOpId, Ty)
collectRuntimeVars = go 0
  where
    go : Nat -> LocalEnv vs -> List (Nat, UOpId, Ty)
    go _ LNil = []
    go i (LCons v rest) =
      maybe (go (S i) rest) (\(u, t) => (i, u, t) :: go (S i) rest) (rtValOf v)

||| Collect every capture slot `(envIdx, subIdx, uid, ty)` referenced by `freeIdxs`,
||| including multi-capture `VStaticCap` bindings.
public export
collectCaptureSlots : List Nat -> LocalEnv vars -> List (Nat, Nat, UOpId, Ty)
collectCaptureSlots freeIdxs = go 0
  where
    tagCaps : Nat -> Nat -> List (UOpId, Ty) -> List (Nat, Nat, UOpId, Ty)
    tagCaps _ _ []            = []
    tagCaps i j ((u, t) :: rs) = (i, j, u, t) :: tagCaps i (S j) rs

    go : Nat -> LocalEnv vs -> List (Nat, Nat, UOpId, Ty)
    go _ LNil = []
    go i (LCons v rest) =
      if not (elem i freeIdxs) then go (S i) rest
      else case v of
        VRuntime u t _    => (i, 0, u, t) :: go (S i) rest
        VRefined u t _    => (i, 0, u, t) :: go (S i) rest
        VStaticCap _ caps => tagCaps i 0 caps ++ go (S i) rest
        _                 => go (S i) rest

public export
remapEnvCaps : List (Nat, Nat, UOpId, Ty) -> LocalEnv vars -> LocalEnv vars
remapEnvCaps mapping = go 0
  where
    findSlot : Nat -> Nat -> List (Nat, Nat, UOpId, Ty) -> Maybe (UOpId, Ty)
    findSlot _ _ [] = Nothing
    findSlot i j ((k, s, u, t) :: rs) = if i == k && j == s then Just (u, t) else findSlot i j rs

    remapCaps : Nat -> Nat -> List (UOpId, Ty) -> List (UOpId, Ty)
    remapCaps _ _ []            = []
    remapCaps i j ((u, t) :: rs) = fromMaybe (u, t) (findSlot i j mapping) :: remapCaps i (S j) rs

    go : Nat -> LocalEnv vs -> LocalEnv vs
    go _ LNil = LNil
    go i (LCons (VRuntime u t m) rest) =
      let (u', t') = fromMaybe (u, t) (findSlot i 0 mapping)
      in LCons (VRuntime u' t' m) (go (S i) rest)
    go i (LCons (VRefined u t stm) rest) =
      let (u', t') = fromMaybe (u, t) (findSlot i 0 mapping)
      in LCons (VRefined u' t' stm) (go (S i) rest)
    go i (LCons (VStaticCap stm caps) rest) =
      LCons (VStaticCap stm (remapCaps i 0 caps)) (go (S i) rest)
    go i (LCons v rest) = LCons v (go (S i) rest)

public export
peelCapLams : {0 vars : Scope} -> LocalEnv vars -> Term vars -> List (UOpId, Ty) -> List (Term vars) ->
              ({0 vs : Scope} -> LocalEnv vs -> Term vs -> List (Term vs) -> r) -> r
peelCapLams lenv (Bind _ x (Lam {}) sc) ((u, t) :: rest) args k =
  peelCapLams (LCons (vRt u t) lenv) sc rest (map weaken args) k
peelCapLams lenv tm _ args k = k lenv tm args

||| Refine static/erased index bindings using runtime fields unpacked from a GADT constructor.
public export
localSubsts : LocalEnv vars -> List ClosedTerm
localSubsts LNil = []
localSubsts (LCons (VStatic tm) vs)      = tm :: localSubsts vs
localSubsts (LCons (VRefined _ _ tm) vs) = tm :: localSubsts vs
localSubsts (LCons _ vs)                 = Erased EmptyFC Placeholder :: localSubsts vs

public export
setLocalVal : Nat -> LocalVal -> LocalEnv vars -> LocalEnv vars
setLocalVal _ _ LNil = LNil
setLocalVal Z     v (LCons _ rest) = LCons v rest
setLocalVal (S k) v (LCons x rest) = LCons x (setLocalVal k v rest)

public export
refineLocalEnv : List (Nat, UOpId, Ty) -> LocalEnv vars -> LocalEnv vars
refineLocalEnv [] lenv = lenv
refineLocalEnv refs lenv = go 0 lenv
  where
    findRef : Nat -> List (Nat, UOpId, Ty) -> Maybe (UOpId, Ty)
    findRef _ []                  = Nothing
    findRef k ((j, u, t) :: rs)   = if k == j then Just (u, t) else findRef k rs

    go : Nat -> LocalEnv vs -> LocalEnv vs
    go _ LNil = LNil
    go i (LCons v rest) =
      let v' = case (v, findRef i refs) of
                 (VStatic stm, Just (u, t)) => VRefined u t stm
                 (VErased,     Just (u, t)) => vRt u t
                 _                          => v
      in LCons v' (go (S i) rest)

||| Abstract live runtime locals of `tm` in `lenv` into leading `Lam` binders,
||| returning a closed template and the runtime capture list in outer-to-inner order.
public export
abstractRuntimeLocals : {0 vars : Scope} -> FC -> LocalEnv vars -> Term vars ->
                        (ClosedTerm, List (UOpId, Ty))
abstractRuntimeLocals fc lenv (Local _ _ idx p) =
  case lookupLocal idx lenv p of
    VStaticCap cTm cCaps => (cTm, cCaps)
    VStatic sTm          => (sTm, [])
    VRuntime u t _       => (Bind fc (MN (known Kx) 0) (Lam fc top Explicit (Erased fc Placeholder)) (Local fc Nothing 0 First), [(u, t)])
    VRefined u t _       => (Bind fc (MN (known Kx) 0) (Lam fc top Explicit (Erased fc Placeholder)) (Local fc Nothing 0 First), [(u, t)])
    VErased              => (Erased fc Placeholder, [])
abstractRuntimeLocals fc lenv tm =
  let slots = collectCaptureSlots (nubNat (liveFreeIndices 0 tm)) lenv
      mkScope : Nat -> List (Nat, Nat, UOpId, Ty) -> (sc : Scope ** SizeOf sc)
      mkScope _ []        = ([] ** zero)
      mkScope n (_ :: rs) = case mkScope (S n) rs of (sc ** sz) => (MN (known Kx) (cast n) :: sc ** suc sz)
  in case mkScope 0 slots of
       (capSc ** capSz) =>
         let findCapVar : (sc : Scope) -> Nat -> Nat -> List (Nat, Nat, UOpId, Ty) -> Maybe (Term sc)
             findCapVar (_ :: scRest) envI subI ((k, s, _, _) :: rs) =
               if k == envI && s == subI then Just (Local fc Nothing 0 First)
               else map weaken (findCapVar scRest envI subI rs)
             findCapVar _ _ _ _ = Nothing
             wClosed : ClosedTerm -> Term capSc
             wClosed ct = replace {p = Term} (appendNilRightNeutral capSc) (weakenNs capSz ct)
             betaApply : Term capSc -> List (Term capSc) -> Term capSc
             betaApply (Bind _ _ (Lam {}) sc) (a :: as) = betaApply (subst a sc) as
             betaApply fn args = foldl (\acc, a => App fc acc a) fn args

             buildSub : Nat -> LocalEnv vs -> SubstEnv vs capSc
             buildSub _ LNil = []
             buildSub i (LCons (VRuntime {}) rest) =
               fromMaybe (Erased fc Placeholder) (findCapVar capSc i 0 slots) :: buildSub (S i) rest
             buildSub i (LCons (VRefined _ _ stm) rest) =
               fromMaybe (wClosed stm) (findCapVar capSc i 0 slots) :: buildSub (S i) rest
             buildSub i (LCons (VStatic stm) rest) = wClosed stm :: buildSub (S i) rest
             buildSub i (LCons (VStaticCap cTm cCaps) rest) =
               let collectSub : Nat -> List (UOpId, Ty) -> List (Term capSc)
                   collectSub _ []        = []
                   collectSub j (_ :: rs) = fromMaybe (Erased fc Placeholder) (findCapVar capSc i j slots) :: collectSub (S j) rs
               in betaApply (wClosed cTm) (collectSub 0 cCaps) :: buildSub (S i) rest
             buildSub i (LCons VErased rest) = Erased fc Placeholder :: buildSub (S i) rest

             stripDeadPLets : {0 vs : Scope} -> Term vs -> Term vs
             stripDeadPLets (Bind bfc x (PLet lfc rig v t) sc) =
               if isErased rig || not (elem 0 (liveFreeIndices 0 sc))
                 then subst (Erased lfc Placeholder) (stripDeadPLets sc)
                 else Bind bfc x (PLet lfc rig (stripDeadPLets v) t) (stripDeadPLets sc)
             stripDeadPLets (Bind bfc x (Let lfc rig v t) sc) = Bind bfc x (Let lfc rig (stripDeadPLets v) t) (stripDeadPLets sc)
             stripDeadPLets (Bind bfc x (Lam lfc rig info dom) sc) = Bind bfc x (Lam lfc rig info dom) (stripDeadPLets sc)
             stripDeadPLets (App afc f a)        = App afc (stripDeadPLets f) (stripDeadPLets a)
             stripDeadPLets (TDelay dfc r t a)   = TDelay dfc r t (stripDeadPLets a)
             stripDeadPLets (TForce ffc r a)     = TForce ffc r (stripDeadPLets a)
             stripDeadPLets (As afc u a p)       = As afc u (stripDeadPLets a) (stripDeadPLets p)
             stripDeadPLets other                = other

             body : Term capSc
             body = stripDeadPLets (substs (envSize lenv) (buildSub 0 lenv) (Core.Name.Scoped.embed tm))
             wrapLams : (sc : Scope) -> Term sc -> ClosedTerm
             wrapLams [] t        = t
             wrapLams (nm :: rs) t = wrapLams rs (Bind fc nm (Lam fc top Explicit (Erased fc Placeholder)) t)
         in (wrapLams capSc body, reverse (map (\(_, _, u, t) => (u, t)) slots))
