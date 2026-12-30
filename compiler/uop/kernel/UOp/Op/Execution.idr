-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Execution axes, shuffle modes, cache hints and synchronization scopes.
module UOp.Op.Execution

import UOp.Bits
import UOp.Control

%default total

public export
data AxisKind
  = AxisLoop | AxisUnroll | AxisUpcast | AxisThread
  | AxisGlobal | AxisLocal | AxisWarp | AxisTensor

public export
axisKindInfo : (op : AxisKind) -> WireSymbol op
axisKindInfo AxisLoop   = TagByte 0 "loop"
axisKindInfo AxisUnroll = TagByte 1 "unroll"
axisKindInfo AxisUpcast = TagByte 2 "upcast"
axisKindInfo AxisThread = TagByte 3 "thread"
axisKindInfo AxisGlobal = TagByte 4 "global"
axisKindInfo AxisLocal  = TagByte 5 "local"
axisKindInfo AxisWarp   = TagByte 6 "warp"
axisKindInfo AxisTensor = TagByte 7 "tensor"

public export
axisKindCode : AxisKind -> Bits8
axisKindCode a = (axisKindInfo a).wireByte

public export
allAxisKinds : List AxisKind
allAxisKinds = [AxisLoop, AxisUnroll, AxisUpcast, AxisThread, AxisGlobal, AxisLocal, AxisWarp, AxisTensor]

public export
axisKindFromCode : Bits8 -> Maybe AxisKind
axisKindFromCode = decodeCodeTable axisKindCode allAxisKinds

public export
0 axisKindFromCodeCanon : (b : Bits8) -> (a : AxisKind) -> axisKindFromCode b = Just a -> axisKindCode a = b
axisKindFromCodeCanon = decodeCodeTableCanon axisKindCode allAxisKinds

public export
Eq AxisKind where
  a == b = axisKindCode a == axisKindCode b

public export
axisKindName : AxisKind -> String
axisKindName a = (axisKindInfo a).mnemonic

public export
data ShuffleMode
  = ShflXor | ShflDown | ShflUp | ShflIdx | ShflBroadcast

public export
shuffleModeInfo : (op : ShuffleMode) -> WireSymbol op
shuffleModeInfo ShflXor       = TagByte 0 "xor"
shuffleModeInfo ShflDown      = TagByte 1 "down"
shuffleModeInfo ShflUp        = TagByte 2 "up"
shuffleModeInfo ShflIdx       = TagByte 3 "idx"
shuffleModeInfo ShflBroadcast = TagByte 4 "broadcast"

public export
shuffleModeCode : ShuffleMode -> Bits8
shuffleModeCode m = (shuffleModeInfo m).wireByte

public export
allShuffleModes : List ShuffleMode
allShuffleModes = [ShflXor, ShflDown, ShflUp, ShflIdx, ShflBroadcast]

public export
shuffleModeFromCode : Bits8 -> Maybe ShuffleMode
shuffleModeFromCode = decodeCodeTable shuffleModeCode allShuffleModes

public export
0 shuffleModeFromCodeCanon : (b : Bits8) -> (m : ShuffleMode) -> shuffleModeFromCode b = Just m -> shuffleModeCode m = b
shuffleModeFromCodeCanon = decodeCodeTableCanon shuffleModeCode allShuffleModes

public export
Eq ShuffleMode where
  a == b = shuffleModeCode a == shuffleModeCode b

public export
shuffleModeName : ShuffleMode -> String
shuffleModeName m = (shuffleModeInfo m).mnemonic

public export
Show ShuffleMode where
  show = shuffleModeName

public export
data CacheHint = CacheDefault | CacheStreaming | CachePersist

public export
cacheHintInfo : (op : CacheHint) -> WireSymbol op
cacheHintInfo CacheDefault   = TagByte 0 "default"
cacheHintInfo CacheStreaming = TagByte 1 "streaming"
cacheHintInfo CachePersist   = TagByte 2 "persist"

public export
cacheHintCode : CacheHint -> Bits8
cacheHintCode c = (cacheHintInfo c).wireByte

public export
allCacheHints : List CacheHint
allCacheHints = [CacheDefault, CacheStreaming, CachePersist]

public export
cacheHintFromCode : Bits8 -> Maybe CacheHint
cacheHintFromCode = decodeCodeTable cacheHintCode allCacheHints

public export
0 cacheHintFromCodeCanon : (b : Bits8) -> (c : CacheHint) -> cacheHintFromCode b = Just c -> cacheHintCode c = b
cacheHintFromCodeCanon = decodeCodeTableCanon cacheHintCode allCacheHints

public export
Eq CacheHint where
  a == b = cacheHintCode a == cacheHintCode b

public export
cacheHintName : CacheHint -> String
cacheHintName c = (cacheHintInfo c).mnemonic

public export
Show CacheHint where
  show = cacheHintName

||| Fences order the issuing thread's memory accesses without waiting.
||| Arrivals require the whole named team and acquire/release shared memory.
||| There is no grid-wide arrival or partial participant mask.
public export
data Sync = FenceThread | FenceDevice | FenceSystem | ArriveWarp | ArriveCta

public export
syncInfo : (op : Sync) -> WireSymbol op
syncInfo FenceThread = TagByte 0 "fence.thread"
syncInfo FenceDevice = TagByte 1 "fence.device"
syncInfo FenceSystem = TagByte 2 "fence.system"
syncInfo ArriveWarp  = TagByte 3 "arrive.warp.shared"
syncInfo ArriveCta   = TagByte 4 "arrive.cta.shared"

public export
syncCode : Sync -> Bits8
syncCode s = (syncInfo s).wireByte

public export
allSyncs : List Sync
allSyncs = [FenceThread, FenceDevice, FenceSystem, ArriveWarp, ArriveCta]

public export
syncFromCode : Bits8 -> Maybe Sync
syncFromCode = decodeCodeTable syncCode allSyncs

public export
0 syncFromCodeCanon : (b : Bits8) -> (s : Sync) -> syncFromCode b = Just s -> syncCode s = b
syncFromCodeCanon = decodeCodeTableCanon syncCode allSyncs

public export
Eq Sync where
  a == b = syncCode a == syncCode b

public export
Show Sync where
  show s = (syncInfo s).mnemonic

public export
data MemScope = ScopeThread | ScopeWarp | ScopeCta | ScopeDevice | ScopeSystem

public export
memScopeInfo : (op : MemScope) -> WireSymbol op
memScopeInfo ScopeThread = TagByte 0 "thread"
memScopeInfo ScopeWarp   = TagByte 1 "warp"
memScopeInfo ScopeCta    = TagByte 2 "cta"
memScopeInfo ScopeDevice = TagByte 3 "device"
memScopeInfo ScopeSystem = TagByte 4 "system"

public export
memScopeCode : MemScope -> Bits8
memScopeCode s = (memScopeInfo s).wireByte

public export
allMemScopes : List MemScope
allMemScopes = [ScopeThread, ScopeWarp, ScopeCta, ScopeDevice, ScopeSystem]

public export
memScopeFromCode : Bits8 -> Maybe MemScope
memScopeFromCode = decodeCodeTable memScopeCode allMemScopes

public export
0 memScopeFromCodeCanon : (b : Bits8) -> (s : MemScope) -> memScopeFromCode b = Just s -> memScopeCode s = b
memScopeFromCodeCanon = decodeCodeTableCanon memScopeCode allMemScopes

public export
Eq MemScope where
  a == b = memScopeCode a == memScopeCode b

public export
memScopeName : MemScope -> String
memScopeName s = (memScopeInfo s).mnemonic

public export
Show MemScope where
  show = memScopeName
