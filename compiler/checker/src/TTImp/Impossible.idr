-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.Impossible

import Core.Env
import Core.Normalise
import Core.Value

import TTImp.TTImp
import TTImp.Elab.App

import Idris.Syntax

%default covering

-- This file contains support for building a guess at the term on the LHS of an
-- 'impossible' case, in order to help build a tree of covered cases for
-- coverage checking. Since the LHS by definition won't be well typed, we are
-- only guessing! But we can still do some type-directed disambiguation of
-- names.
-- Constants (fromInteger/fromString etc) won't be supported, because in general
-- they involve resolving interfaces - they'll just become unmatchable patterns.

match : {auto c : Ref Ctxt Defs} ->
        ClosedNF -> (Name, Int, GlobalDef) -> Core Bool
match ntyRaw (_, _, gdef)
    = do defs <- get Ctxt
         nty <- liftNbE (whnfView defs Env.empty ntyRaw)
         case nty of
           NApp {} => pure True
           NErased {} => pure True
           _ => do
             (_, retRaw) <- signature defs Env.empty !(nf defs Env.empty gdef.type)
             ret <- liftNbE (whnfView defs Env.empty retRaw)
             pure (sameRet nty ret)
  where
    sameRet : ClosedNF -> ClosedNF -> Bool
    sameRet _ (NApp {}) = True
    sameRet _ (NErased {}) = True
    sameRet (NTCon _ n _ _) (NTCon _ n' _ _) = n == n'
    sameRet (NPrimVal _ c) (NPrimVal _ c') = c == c'
    sameRet (NType {}) (NType {}) = True
    sameRet _ _ = False

dropNoMatch : {auto c : Ref Ctxt Defs} ->
              Maybe ClosedNF -> List (Name, Int, GlobalDef) ->
              Core (List (Name, Int, GlobalDef))
dropNoMatch Nothing ts = pure ts
dropNoMatch (Just nty) ts
    = -- if the return type of a thing in ts doesn't match nty, drop it
      filterM (match nty) ts

nextVar : {auto q : Ref QVar Int} ->
          FC -> Core ClosedTerm
nextVar fc
    = do i <- get QVar
         put QVar (i + 1)
         pure (Ref fc Bound (MN (known Kimp) i))

anything : FC -> WithFC RawImp
anything fc = MkFCVal fc (Implicit fc False)

-- A type whose first binders are explicit, however it takes them.
explicitFirst : Nat -> Term vs -> Term vs
explicitFirst (S k) (Bind fc x (Pi pfc r _ ty) sc)
    = Bind fc x (Pi pfc r Explicit ty) (explicitFirst k sc)
explicitFirst _ ty = ty

badClause : {auto c : Ref Ctxt Defs} ->
            ClosedTerm ->
            List (WithFC RawImp) ->
            List (WithFC RawImp) ->
            List (Name, WithFC RawImp) ->
            Core a
badClause fn exps autos named
   = throw (GenericMsg (getLoc fn)
            ("Badly formed impossible clause "
               ++ show (!(toFullNames fn),
                        rawImpKey . WithFC.val <$> exps,
                        rawImpKey . WithFC.val <$> autos,
                        mapSnd (rawImpKey . WithFC.val) <$> named)))

-- A constant of a primitive type, or a type, where its own type is expected.
constant : {auto c : Ref Ctxt Defs} ->
           Maybe ClosedClosure -> ClosedTerm -> Maybe PrimType -> Core ClosedTerm
constant mty tm prim
    = do defs <- get Ctxt
         mtyNF <- traverseOpt (\cl => evalClosure defs cl >>= liftNbE . whnfView defs Env.empty) mty
         case (prim, mtyNF) of
              (Nothing, Just (NType {})) => pure tm
              (Just t1, Just (NPrimVal _ (PrT t2))) => if t1 == t2 then pure tm else mismatch
              _ => mismatch
  where
    mismatch : Core ClosedTerm
    mismatch = throw $ GenericMsg (getLoc tm) "\{show tm} does not match expected type"

mutual
  processArgs : {auto c : Ref Ctxt Defs} ->
                {auto s : Ref Syn SyntaxInfo} ->
                {auto q : Ref QVar Int} ->
                NestedNames vars ->
                Bool -> -- should be fully applied
                ClosedTerm -> ClosedNF ->
                (expargs : List (WithFC RawImp)) ->
                (autoargs : List (WithFC RawImp)) ->
                (namedargs : List (Name, WithFC RawImp)) ->
                Core ClosedTerm
  processArgs nest con fn tyRaw exps autos named = do
    defs <- get Ctxt
    ty <- liftNbE (whnfView defs Env.empty tyRaw)
    processArgsForced nest con fn ty exps autos named

  processArgsForced : {auto c : Ref Ctxt Defs} ->
                      {auto s : Ref Syn SyntaxInfo} ->
                      {auto q : Ref QVar Int} ->
                      NestedNames vars ->
                      Bool ->
                      ClosedTerm -> ClosedNF ->
                      (expargs : List (WithFC RawImp)) ->
                      (autoargs : List (WithFC RawImp)) ->
                      (namedargs : List (Name, WithFC RawImp)) ->
                      Core ClosedTerm
  processArgsForced nest con fn (NBind _ x (Pi _ _ Explicit ty) sc) (e :: exps) autos named
     = do e' <- mkTerm nest e.val (Just ty)
          defs <- get Ctxt
          processArgs nest con (App e.fc fn e')
                      !(applyScope defs sc (toClosure defaultOpts Env.empty e'))
                      exps autos named
  processArgsForced nest con fn ty@(NBind _ x (Pi _ _ Explicit _) _) [] autos named
     = case findNamed x named of
          Just ((_, e), named') => processArgsForced nest con fn ty [e] autos named'
          Nothing =>
            case (con, findBindAllExpPattern named) of
              (_, Just e) => processArgsForced nest con fn ty [e] autos named
              (True, Nothing) => throw $ GenericMsg (getLoc fn) $
                                   "Cannot match on a partially applied constructor: "
                                   ++ show !(toFullNames fn)
              _ => if null autos && null named then pure fn else badClause fn [] autos named
  processArgsForced nest con fn (NBind bfc x (Pi pfc r AutoImplicit ty) sc) exps (e :: autos) named
     = processArgsForced nest con fn (NBind bfc x (Pi pfc r Explicit ty) sc) (e :: exps) autos named
  processArgsForced nest con fn (NBind bfc x (Pi pfc r _ ty) sc) exps autos named
     = let ((_, e), named') = fromMaybe ((x, anything (getLoc fn)), named) (findNamed x named) in
           processArgsForced nest con fn (NBind bfc x (Pi pfc r Explicit ty) sc) (e :: exps) autos named'
  processArgsForced _ _ fn _ [] [] [] = pure fn
  processArgsForced _ _ fn _ [] [] [(UN Underscore, MkFCVal _ (Implicit _ True))] = pure fn
  processArgsForced _ _ fn _ (x :: _) _ _
     = throw $ GenericMsg x.fc "Too many arguments"
  processArgsForced _ _ fn _ exps autos named
     = badClause fn exps autos named

  buildApp : {auto c : Ref Ctxt Defs} ->
             {auto s : Ref Syn SyntaxInfo} ->
             {auto q : Ref QVar Int} ->
             NestedNames vars -> FC -> Name -> Maybe ClosedClosure ->
             (expargs : List (WithFC RawImp)) ->
             (autoargs : List (WithFC RawImp)) ->
             (namedargs : List (Name, WithFC RawImp)) ->
             Core ClosedTerm
  buildApp nest fc source mty exps autos named
      = do defs <- get Ctxt
           let n = mapNestedName nest source
           prims <- getPrimitiveNames
           when (n `elem` prims) $
               throw (GenericMsg fc "Can't deal with \{show n} in impossible clauses yet")

           gdefs <- lookupNameBy id n (gamma defs)
           mty' <- traverseOpt (evalClosure defs) mty
           [(n', i, gdef)] <- dropNoMatch mty' gdefs
              | [] => if length gdefs == 0
                        then throw (UndefinedName fc n)
                        else throw $ GenericMsg fc "\{show n} does not match expected type"
              | ts => throw $ AmbiguousName fc (map fst ts)
           -- #899 type & data constructors are marked as such, so that the
           -- coverage checker splits on them. An argument with any other head
           -- says nothing of its value, so it stands for every value.
           let nameType = getDefNameType gdef
           let con = isJust (isCon nameType)
           let True = con || isNothing mty
                | False => nextVar fc
           -- A name of a block is applied to all the block's environment,
           -- each variable of which may be anything.
           let entry = lookup source (names nest) <|> lookup (Resolved i) (names nest)
           let around : Nat = maybe 0 (\ (_, app) => length (nestedArgs app)) entry
           tynf <- nf defs Env.empty (explicitFirst around gdef.type)
           processArgs nest con (Ref fc nameType (Resolved i)) tynf
                       (replicate around (anything fc) ++ exps) autos named

  mkTerm : {auto c : Ref Ctxt Defs} ->
           {auto s : Ref Syn SyntaxInfo} ->
           {auto q : Ref QVar Int} ->
           NestedNames vars -> RawImp -> Maybe ClosedClosure ->
           Core ClosedTerm
  mkTerm nest tm mty = go tm [] [] []
    where
      go : RawImp ->
          (expargs : List (WithFC RawImp)) ->
          (autoargs : List (WithFC RawImp)) ->
          (namedargs : List (Name, WithFC RawImp)) ->
          Core ClosedTerm
      go (IVar fc n) exps autos named
        = buildApp nest fc n mty exps autos named
      go (IAs fc fc' u n pat) exps autos named
        = go pat exps autos named
      go (IApp fc fn arg) exps autos named
        = go fn (MkFCVal fc arg :: exps) autos named
      go (IWithApp fc fn arg) exps autos named
        = go fn (MkFCVal fc arg :: exps) autos named
      go (IAutoApp fc fn arg) exps autos named
        = go fn exps (MkFCVal fc arg :: autos) named
      go (INamedApp fc fn nm arg) exps autos named
        = go fn exps autos ((nm, MkFCVal fc arg) :: named)
      go (IMustUnify fc _ _) _ _ _ = nextVar fc
      go (IPrimVal fc c) _ _ _ = constant mty (PrimVal fc c) (primType c)
      go (IType fc) _ _ _ = constant mty (TType fc $ MN (known Ktop) 0) Nothing
      -- We're taking UniqueDefault here, _and_ we're falling through to error otherwise, which is sketchy.
      -- One option is to try each and emit an AmbiguousElab? We maybe should respect `UniqueDefault` if there
      -- is no evidence (mty), but we should _try_ to resolve here if there is an mty.
      go (IAlternative _ (UniqueDefault tm) _) exps autos named
        = go tm exps autos named
      -- As upstream's alternative for the same syntax did, its default: the
      -- value reading.
      go (ITypeOrValue fc ovl) exps autos named
        = go (valueReading fc ovl) exps autos named
      go (Implicit fc _) _ _ _ = nextVar fc
      go (IBindVar fc _) _ _ _ = nextVar fc
      go tm _ _ _
        = throw $ GenericMsg (getFC tm) "Unsupported term in impossible clause: \{rawImpKey tm}"

-- Given an LHS that is declared 'impossible', build a term to match from,
-- so that when we build the case tree for checking coverage, we take into
-- account the impossible clauses
export
getImpossibleTerm : {auto c : Ref Ctxt Defs} ->
                    {auto s : Ref Syn SyntaxInfo} ->
                    NestedNames vars -> RawImp -> Core ClosedTerm
getImpossibleTerm nest tm
    = do q <- newRef QVar (the Int 0)
         mkTerm nest tm Nothing
