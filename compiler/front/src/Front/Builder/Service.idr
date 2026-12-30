-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Grant library and R2I v6 Rust/runtime calls for declarations in one checked world.
module Front.Builder.Service

import Core.Context
import Core.Core
import Core.Name.Ident
import Data.DPair
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.String
import Decidable.Equality
import Front.Diag
import Front.Lower.Env
import Front.Prims.Types
import Idris.Snapshot
import UOp.ExtSym
import UOp.Types
import Front.Builder.Signature

%default total

public export
data Provider hook = LibraryHook hook | ImportLeaf RustLeaf

public export
Eq hook => Eq (Provider hook) where
  LibraryHook a == LibraryHook b = a == b
  ImportLeaf a  == ImportLeaf b  = a == b
  _             == _             = False

public export
data HookPolicy = RefusalHook | TrustedStdlibHook

public export
Eq HookPolicy where
  RefusalHook       == RefusalHook       = True
  TrustedStdlibHook == TrustedStdlibHook = True
  _                 == _                 = False

public export
isCallableDef : Def -> Bool
isCallableDef (PMDef {})      = True
isCallableDef (ForeignDef {}) = True
isCallableDef (ExternDef {})  = True
isCallableDef _               = False

public export
ownNamespace : Declaration w gd -> Bool
ownNamespace decl = case declarationName decl of
  NS ns _ => ns == miAsNamespace (producerModule decl)
  _       => False

||| Shared ABI type checker parameterized over head opening (`normaliseHead`
||| from `Front.Lower.State`, shared between `sealProviders` and `Front.Lower.Call`).
public export
ioTyOkWith : Monad m => (ClosedTerm -> m ClosedTerm) -> PrimType -> Ty -> ClosedTerm -> m Bool
ioTyOkWith openTm word expected raw = do
  tm <- openTm raw
  pure $ case tm of
    PrimVal _ (PrT pt) =>
      if expected == ti64 then pt == word || (word == IntType && pt == Int64Type)
      else expected /= TUnit && primTypeToTy pt == expected
    t => case unwindApp t of
      (Ref _ (TyCon _) n, args) =>
        case classifyTyConName n of
          Just STBuffer => expected == TBuffer && isNil args
          Just STUnit   => expected == TUnit && isNil args
          Just STBool   => expected == TBool && isNil args
          Just STNat    => expected == TBig && isNil args
          Just STHandle  => expected == ti64 && length args <= 1
          Just STOSClock => expected == ti64 && isNil args
          _              => False
      _ => False

public export
ioResultWith : Monad m => (ClosedTerm -> m ClosedTerm) -> PrimType -> List Ty -> ClosedTerm -> m (Maybe ClosedTerm)
ioResultWith openTm word (t :: ts) raw = do
  Bind _ _ (Pi _ rig Explicit dom) cod <- openTm raw | _ => pure Nothing
  let Just rest = shrink cod (Drop Refl) | _ => pure Nothing
  okT <- ioTyOkWith openTm word t dom
  if rig == top && okT then ioResultWith openTm word ts rest else pure Nothing
ioResultWith openTm word [] raw = do
  Bind _ _ (Pi _ rig Explicit dom) cod <- openTm raw | _ => pure Nothing
  let Just rest = shrink cod (Drop Refl) | _ => pure Nothing
  if not (isLinear rig) then pure Nothing else do
    PrimVal _ (PrT WorldType) <- openTm dom | _ => pure Nothing
    restTm <- openTm rest
    let (Ref _ (TyCon _) io, [inner]) = unwindApp restTm | _ => pure Nothing
    pure (if classifyTyConName io == Just STIORes then Just inner else Nothing)

public export
ioAbiOkWith : Monad m => (ClosedTerm -> m ClosedTerm) -> PrimType -> List Ty -> Ty -> ClosedTerm -> m Bool
ioAbiOkWith openTm word tys ret raw = do
  Just inner <- ioResultWith openTm word tys raw | Nothing => pure False
  ioTyOkWith openTm word ret inner

public export
pureAbiOkWith : Monad m => (ClosedTerm -> m ClosedTerm) -> PrimType -> List Ty -> Ty -> ClosedTerm -> m Bool
pureAbiOkWith openTm word (t :: ts) ret raw = do
  Bind _ _ (Pi _ rig Explicit dom) cod <- openTm raw | _ => pure False
  let Just rest = shrink cod (Drop Refl) | _ => pure False
  okT <- ioTyOkWith openTm word t dom
  if rig == top && okT then pureAbiOkWith openTm word ts ret rest else pure False
pureAbiOkWith openTm word [] ret raw = ioTyOkWith openTm word ret raw

public export
importIsPure : RustLeaf -> Bool
importIsPure leaf = case leaf.signature of
  RustDirectPure _ _ => True
  _                  => False

public export
importWordType : RustLeaf -> PrimType
importWordType leaf = case leaf.pkgKind of
  SealedRuntime => IntType
  _             => Int64Type

public export
importDefOk : (w : CheckedWorld) -> RustLeaf -> Declaration w gd -> Bool
importDefOk w leaf decl =
  let wantAr = if importIsPure leaf then length leaf.operands else S (length leaf.operands)
  in case (declarationDef decl).definition of
    ExternDef ar    => ar == wantAr
    ForeignDef ar _ => leaf.pkgKind == SealedRuntime && ar == wantAr
    PMDef _ ps _    => leaf.pkgKind == SealedRuntime && ownNamespace decl && length ps == wantAr
    _               => False

public export
importDeclOkWith : Monad m => (ClosedTerm -> m ClosedTerm) -> (w : CheckedWorld) -> RustLeaf -> Declaration w gd -> m Bool
importDeclOkWith openTm w leaf decl =
  if not (importDefOk w leaf decl) then pure False
  else
    let word  = importWordType leaf
        spine = declarationSpine w decl
    in if importIsPure leaf then pureAbiOkWith openTm word leaf.operands leaf.result spine
                            else ioAbiOkWith openTm word leaf.operands leaf.result spine

-- The approved image binds the exact checked-world declaration, non-root
-- origin, ABI check, and authorized R2I v6 operation. Resolving the same name
-- in a new image or supplying an unverified hook policy is unrepresentable.
public export
data Permitted : (0 w : CheckedWorld) -> (0 imports : RustRegistry) ->
                 (0 key : (Digest, Name)) -> Provider hook -> Type where
  PermitImport : {0 gd : GlobalDef} -> (0 decl : Declaration w gd) ->
                 (0 keyEq : (producerKey decl, declarationName decl) = key) ->
                 (0 notRoot : (producerModule decl /= worldRoot w) = True) ->
                 (0 resolved : (resolveImport imports leaf.symbol == Just leaf) = True) ->
                 (0 defOk : importDefOk w leaf decl = True) ->
                 Permitted w imports key (ImportLeaf leaf)
  PermitRefusalHook : {0 gd : GlobalDef} -> (0 decl : Declaration w gd) ->
                      (0 keyEq : (producerKey decl, declarationName decl) = key) ->
                      Permitted w imports key (LibraryHook h)
  PermitStdlibHook : {0 gd : GlobalDef} -> (0 decl : Declaration w gd) ->
                     (0 keyEq : (producerKey decl, declarationName decl) = key) ->
                     (0 notRoot : (producerModule decl /= worldRoot w) = True) ->
                     (0 ownNs : ownNamespace decl = True) ->
                     (0 callable : isCallableDef gd.definition = True) ->
                     Permitted w imports key (LibraryHook h)

public export
record ApprovedEntry (0 hook : Type) (0 w : CheckedWorld) (0 imports : RustRegistry) where
  constructor MkApprovedEntry
  0 entryKey : (Digest, Name)
  entryOp    : Provider hook
  0 entryOk  : Permitted w imports entryKey entryOp

export
record Providers (0 hook : Type) (0 w : CheckedWorld) (0 imports : RustRegistry) where
  constructor ApprovedImages
  approved : SortedMap (Digest, Name) (ApprovedEntry hook w imports)

export 0 Granted : Providers hook w imports -> Declaration w gd -> Provider hook -> Type
Granted {w} {imports} sources decl op =
  (entryKey : (Digest, Name) ** ok : Permitted w imports entryKey op **
    SortedMap.lookup (producerKey decl, declarationName decl) sources.approved = Just (MkApprovedEntry entryKey op ok))

export
provider : (sources : Providers hook w imports) -> (gd : GlobalDef) -> (decl : Declaration w gd) ->
           Maybe (Subset (Provider hook) (Granted sources decl))
provider sources _ decl with (SortedMap.lookup (producerKey decl, declarationName decl) sources.approved) proof hit
  _ | Nothing = Nothing
  _ | Just (MkApprovedEntry k op ok) = Just (Element op (k ** ok ** hit))

-- Seal a closed, conflict-free `Providers` catalogue from checked file
-- declarations only: rejects conflicting entries for the same declaration in
-- either insertion order, verifies full pure/IO ABI on R2I v6 imports
-- (generated crates, sealed `idris_rt.r2i`, direct imports), and refuses
-- unregistered Rust leaves.
export
sealProviders : {auto c : Ref Ctxt Defs} -> Eq hook =>
                (openTm : ClosedTerm -> Core ClosedTerm) ->
                (sourceWorld : CheckedWorld) ->
                (imports : RustRegistry) ->
                (rustLeaves : List RustLeaf) ->
                (userMods : List ModuleIdent) ->
                (hooks : List (Name, hook, HookPolicy)) ->
                Core (Either FrontErr (Providers hook sourceWorld imports))
sealProviders openTm sourceWorld imports rustLeaves userMods hooks = do
  Right m1 <- foldE addHook SortedMap.empty hooks | Left err => pure (Left err)
  Right m2 <- foldE addImport m1 rustLeaves | Left err => pure (Left err)
  pure (Right (ApprovedImages m2))
  where
    0 ApprovedMap : Type
    ApprovedMap = SortedMap (Digest, Name) (ApprovedEntry hook sourceWorld imports)

    foldE : (ApprovedMap -> b -> Core (Either FrontErr ApprovedMap)) -> ApprovedMap -> List b ->
            Core (Either FrontErr ApprovedMap)
    foldE _ acc [] = pure (Right acc)
    foldE f acc (x :: xs) = do
      Right acc' <- f acc x | Left err => pure (Left err)
      foldE f acc' xs

    mkName : List String -> String -> Core (ModuleIdent, Name)
    mkName modSegs leafStr = do
      mi <- nsAsModuleIdent . nsOf <$> traverse intern modSegs
      leaf <- intern leafStr
      pure (mi, NS (miAsNamespace mi) (UN (Basic leaf)))

    insertUnique : FC -> Name -> (Digest, Name) -> ApprovedEntry hook sourceWorld imports ->
                   ApprovedMap -> Either FrontErr ApprovedMap
    insertUnique fc nm key entry acc = case SortedMap.lookup key acc of
      Nothing => Right (SortedMap.insert key entry acc)
      Just prev =>
        if prev.entryOp == entry.entryOp then Right acc
        else Left (refuse RefForeign fc ("conflicting provider entries for " ++ show nm)
                     "ensure each declaration maps to a single unambiguous provider")

    notRootMod : {0 gd : GlobalDef} -> (decl : Declaration sourceWorld gd) ->
                 Maybe ((producerModule decl /= worldRoot sourceWorld) = True)
    notRootMod decl = checkTrue (producerModule decl /= worldRoot sourceWorld)

    parsePrimName : String -> Core (Maybe Name)
    parsePrimName s = do
      let parts = forget (split (== '.') s)
      case reverse parts of
        [] => pure Nothing
        (leafStr :: revMods) => do
          (_, nm) <- mkName (reverse revMods) leafStr
          pure (Just nm)

    addImport : ApprovedMap -> RustLeaf -> Core (Either FrontErr ApprovedMap)
    addImport acc leaf with (resolveImport imports leaf.symbol == Just leaf) proof resOk
      _ | False = pure (Left (refuse RefForeign EmptyFC ("unregistered Rust import leaf " ++ leaf.symbol) "ensure NativeBindings matches RustRegistry"))
      _ | True  =
        -- Compiler-internal sealed runtime symbols carry no Idris declaration to bind.
        if leaf.pkgKind == SealedRuntime && isPrefixOf "_internal." leaf.primitive then pure (Right acc)
        else do
          Just nm <- parsePrimName leaf.primitive | Nothing => pure (Right acc)
          Just (gd ** decl) <- resolveDeclaration sourceWorld nm | Nothing => pure (Right acc)
          let False = elem (producerModule decl) userMods | True => pure (Right acc)
          Just nr <- pure (notRootMod decl) | Nothing => pure (Right acc)
          let allowedKind = case gd.definition of
                ExternDef _    => True
                ForeignDef _ _ => leaf.pkgKind == SealedRuntime
                PMDef {}       => leaf.pkgKind == SealedRuntime && ownNamespace decl
                _              => False
          if not allowedKind
            then pure (Left (refuse RefForeign gd.location ("invalid Rust import definition for " ++ show nm)
                               (if leaf.pkgKind == SealedRuntime
                                  then "expected %extern, %foreign, or own-namespace stdlib definition"
                                  else "expected %extern declaration")))
            else do
              Just defPrf <- pure (checkTrue (importDefOk sourceWorld leaf decl))
                | Nothing => pure (Left (refuse RefForeign gd.location ("Rust import arity mismatch for " ++ show nm)
                                           "regenerate bindings matching the R2I v6 package ABI"))
              True <- importDeclOkWith @{Core.Core.Monad.CORE} openTm sourceWorld leaf decl
                | False => pure (Left (refuse RefForeign gd.location ("Rust import signature mismatch for " ++ show nm)
                                            "regenerate bindings matching the R2I v6 package ABI"))
              pure (insertUnique gd.location nm (producerKey decl, declarationName decl)
                      (MkApprovedEntry _ (ImportLeaf leaf) (PermitImport decl Refl nr resOk defPrf)) acc)

    addHook : ApprovedMap -> (Name, hook, HookPolicy) -> Core (Either FrontErr ApprovedMap)
    addHook acc (nm, h, policy) = do
      Just (gd ** decl) <- resolveDeclaration sourceWorld nm | Nothing => pure (Right acc)
      case policy of
        RefusalHook =>
          pure (insertUnique gd.location nm (producerKey decl, declarationName decl)
                  (MkApprovedEntry _ (LibraryHook h) (PermitRefusalHook decl Refl)) acc)
        TrustedStdlibHook =>
          if elem (producerModule decl) userMods then pure (Right acc)
          else case (notRootMod decl, checkTrue (ownNamespace decl), checkTrue (isCallableDef gd.definition)) of
            (Just nr, Just ownNsPrf, Just callPrf) =>
              pure (insertUnique gd.location nm (producerKey decl, declarationName decl)
                      (MkApprovedEntry _ (LibraryHook h) (PermitStdlibHook decl Refl nr ownNsPrf callPrf)) acc)
            _ => pure (Right acc)
