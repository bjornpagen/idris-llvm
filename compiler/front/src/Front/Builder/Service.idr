-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Grant library, service and Rust calls for declarations in one checked world.
module Front.Builder.Service

import Core.Context
import Core.Name.Ident
import Core.Normalise.Run
import Data.DPair
import Data.List
import Data.List1
import Data.Maybe
import Data.String
import Decidable.Equality
import Front.Diag
import Front.Lower.Env
import Front.Prims.Types
import Hash.KT128
import Idris.Snapshot
import Data.SortedMap
import UOp.ExtSym
import UOp.Typed
import UOp.Types
import Front.Builder.Signature
import Front.Builder.Sequence

%default total

public export
isServiceSym : BuiltinSym -> Bool
isServiceSym SymIoGrant       = True
isServiceSym SymIoJobs        = True
isServiceSym SymPhysicalLink  = True
isServiceSym SymPhysicalInput = True
isServiceSym SymPhysicalReply = True
isServiceSym SymKt128Init     = True
isServiceSym SymKt128Update   = True
isServiceSym SymKt128Finalize = True
isServiceSym SymKt128Oneshot  = True
isServiceSym _                = False

public export
record PlainSym where
  constructor MkPlainSym
  rawSym : BuiltinSym
  0 nonService : isServiceSym rawSym = False

public export
Eq PlainSym where
  a == b = a.rawSym == b.rawSym

public export
plainSym : (bs : BuiltinSym) -> {auto 0 nonService : isServiceSym bs = False} -> PlainSym
plainSym bs = MkPlainSym bs nonService

public export
data Provider hook = LibraryHook hook | Service BuiltinSym | ImportLeaf RustLeaf

public export
Eq hook => Eq (Provider hook) where
  LibraryHook a == LibraryHook b = a == b
  Service a     == Service b     = a == b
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
isCallableDef (PMDef {})     = True
isCallableDef (ForeignDef {}) = True
isCallableDef (ExternDef {}) = True
isCallableDef _              = False

public export
ownNamespace : Declaration w gd -> Bool
ownNamespace decl = case declarationName decl of
  NS ns _ => ns == miAsNamespace (producerModule decl)
  _       => False

-- Shared IO ABI checker parameterized over head opening (`Just . stripWrap`
-- for concrete TTC-stored signatures in `Builder`, `normaliseHead` in `Call`).
public export
ioTyOkWith : Monad m => (ClosedTerm -> m ClosedTerm) -> PrimType -> Ty -> ClosedTerm -> m Bool
ioTyOkWith openTm word expected raw = do
  tm <- openTm raw
  pure $ case tm of
    PrimVal _ (PrT pt) =>
      if expected == ti64 then pt == word
      else expected /= TUnit && primTypeToTy pt == expected
    t => case unwindApp t of
      (Ref _ (TyCon _) n, []) =>
        let cls = classifyTyConName n in
        (expected == TBuffer && cls == Just STBuffer) || (expected == TUnit && cls == Just STUnit)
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

ioAbiOk : PrimType -> List Ty -> Ty -> ClosedTerm -> Bool
ioAbiOk word tys ret raw = ioAbiOkWith (Just . stripWrap) word tys ret raw == Just True

public export
serviceDeclOk : (w : CheckedWorld) -> BuiltinSym -> Declaration w gd -> Bool
serviceDeclOk w sym decl =
  let abi = builtinExtSym sym in
  case (declarationDef decl).definition of
    ForeignDef ar cs => ar == S (length abi.params) && elem ("idris-llvm:" ++ abi.name) cs &&
                        ioAbiOk IntType (map fst abi.params) abi.ret (declarationSpine w decl)
    _ => False

public export
importDeclOk : (w : CheckedWorld) -> RustLeaf -> Declaration w gd -> Bool
importDeclOk w leaf decl =
  case (declarationDef decl).definition of
    ExternDef ar => ar == S (length leaf.operands) && ioAbiOk Int64Type leaf.operands leaf.result (declarationSpine w decl)
    _ => False

-- The approved image binds the exact checked-world declaration, non-root
-- origin, ABI check, and authorized operation. Resolving the same name in a
-- new image or supplying an unverified hook policy is unrepresentable.
public export
data Permitted : (0 w : CheckedWorld) -> (0 imports : RustRegistry) ->
                 (0 key : (Digest, Name)) -> Provider hook -> Type where
  PermitImport : {0 gd : GlobalDef} -> (0 decl : Declaration w gd) ->
                 (0 keyEq : (producerKey decl, declarationName decl) = key) ->
                 (0 notRoot : (producerModule decl /= worldRoot w) = True) ->
                 (0 resolved : (resolveImport imports leaf.symbol == Just leaf) = True) ->
                 (0 abiOk : importDeclOk w leaf decl = True) ->
                 Permitted w imports key (ImportLeaf leaf)
  PermitService : {0 gd : GlobalDef} -> (0 decl : Declaration w gd) ->
                  (0 keyEq : (producerKey decl, declarationName decl) = key) ->
                  (0 notRoot : (producerModule decl /= worldRoot w) = True) ->
                  (0 allowed : isServiceSym service = True) ->
                  (0 abiOk : serviceDeclOk w service decl = True) ->
                  Permitted w imports key (Service service)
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

public export
record ServiceSpec where
  constructor MkServiceSpec
  serviceMod  : List String
  serviceName : String
  serviceSym  : BuiltinSym
  0 allowed   : isServiceSym serviceSym = True

export
serviceCatalogue : List ServiceSpec
serviceCatalogue =
  [ MkServiceSpec ["Concurrent", "Process"]  "prim__grant"         SymIoGrant       Refl
  , MkServiceSpec ["Concurrent", "Process"]  "prim__jobs"          SymIoJobs        Refl
  , MkServiceSpec ["Concurrent", "Shard"] "prim__physicalLink" SymPhysicalLink Refl
  , MkServiceSpec ["Concurrent", "Shard"] "prim__physicalInput" SymPhysicalInput Refl
  , MkServiceSpec ["Concurrent", "Shard"] "prim__physicalReply" SymPhysicalReply Refl
  , MkServiceSpec ["Hash", "KT128", "Internal"] "prim__kt128Init"     SymKt128Init     Refl
  , MkServiceSpec ["Hash", "KT128", "Internal"] "prim__kt128Update"   SymKt128Update   Refl
  , MkServiceSpec ["Hash", "KT128", "Internal"] "prim__kt128Finalize" SymKt128Finalize Refl
  , MkServiceSpec ["Hash", "KT128", "Internal"] "prim__kt128Oneshot"  SymKt128Oneshot  Refl
  ]

-- Seal a closed, conflict-free `Providers` catalogue from checked file
-- declarations only: rejects conflicting entries for the same declaration in
-- either insertion order, verifies full IO ABI on Services and Rust imports,
-- and refuses unregistered Rust leaves.
export
sealProviders : {auto c : Ref Ctxt Defs} -> Eq hook =>
                (sourceWorld : CheckedWorld) ->
                (imports : RustRegistry) ->
                (rustLeaves : List RustLeaf) ->
                (userMods : List ModuleIdent) ->
                (hooks : List (Name, hook, HookPolicy)) ->
                Core (Either FrontErr (Providers hook sourceWorld imports))
sealProviders sourceWorld imports rustLeaves userMods hooks = do
  Right m1 <- foldE addHook SortedMap.empty hooks | Left err => pure (Left err)
  Right m2 <- foldE addImport m1 rustLeaves | Left err => pure (Left err)
  Right m3 <- foldE addService m2 serviceCatalogue | Left err => pure (Left err)
  pure (Right (ApprovedImages m3))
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

    addService : ApprovedMap -> ServiceSpec -> Core (Either FrontErr ApprovedMap)
    addService acc spec = do
      (mi, nm) <- mkName spec.serviceMod spec.serviceName
      Just (gd ** decl) <- resolveDeclaration sourceWorld nm | Nothing => pure (Right acc)
      let False = elem (producerModule decl) userMods | True => pure (Right acc)
      let True  = producerModule decl == mi | False => pure (Right acc)
      Just nr <- pure (notRootMod decl) | Nothing => pure (Right acc)
      let abi = builtinExtSym spec.serviceSym
      let ForeignDef _ _ = gd.definition
        | _ => pure (Left (refuse RefForeign gd.location ("invalid service definition for " ++ show nm) "expected %foreign idris-llvm service"))
      Just abiPrf <- pure (checkTrue (serviceDeclOk sourceWorld spec.serviceSym decl))
        | Nothing => pure (Left (refuse RefForeign gd.location ("service ABI/signature mismatch for " ++ show nm) ("expected idris-llvm:" ++ abi.name)))
      pure (insertUnique gd.location nm (producerKey decl, declarationName decl)
              (MkApprovedEntry _ (Service spec.serviceSym) (PermitService decl Refl nr spec.allowed abiPrf)) acc)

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
      _ | True  = do
        Just nm <- parsePrimName leaf.primitive | Nothing => pure (Right acc)
        Just (gd ** decl) <- resolveDeclaration sourceWorld nm | Nothing => pure (Right acc)
        let False = elem (producerModule decl) userMods | True => pure (Right acc)
        Just nr <- pure (notRootMod decl) | Nothing => pure (Right acc)
        let ExternDef _ = gd.definition
          | _ => pure (Left (refuse RefForeign gd.location ("invalid Rust import definition for " ++ show nm) "expected %extern declaration"))
        Just abiPrf <- pure (checkTrue (importDeclOk sourceWorld leaf decl))
          | Nothing => pure (Left (refuse RefForeign gd.location ("Rust import signature mismatch for " ++ show nm) "regenerate bindings matching the Rust package ABI"))
        pure (insertUnique gd.location nm (producerKey decl, declarationName decl)
                (MkApprovedEntry _ (ImportLeaf leaf) (PermitImport decl Refl nr resOk abiPrf)) acc)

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
