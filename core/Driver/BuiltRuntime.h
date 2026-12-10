// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The runtime archives the build made, by the SHA-256 digests of their
// files: the runtime, which every shipped program links; and the checked
// runtime, the same units told to keep a dead cell's memory and end a
// program that counts it, which tests compile programs with. A compilation
// joins a runtime prepared from one of them and from no other archive
// (idr/Driver/Runtime.h), and its program is made for the variant that
// archive is. The list is idris-mlir's own unit, which the build writes
// whenever an archive is (foreign/idr/RuntimeDigest.cmake); this header
// needs nothing but what the driver's library and that unit are compiled
// with, the dialect's enums among it.
#ifndef IDR_DRIVER_BUILTRUNTIME_H
#define IDR_DRIVER_BUILTRUNTIME_H

#include "idr/IR/IdrDialect.h"

#include "llvm/ADT/ArrayRef.h"
#include "llvm/ADT/StringRef.h"

#include <array>
#include <cstdint>

namespace idr::driver {

// The SHA-256 digest of an archive's file: its 32 bytes, as LLVM's SHA256
// gives them. Hex is how a message shows one, never how one is held.
using ArchiveDigest = std::array<std::uint8_t, 32>;

// One archive the build made: its file's name, for a message; its digest;
// and the runtime it is.
struct BuiltArchive {
  llvm::StringLiteral name;
  ArchiveDigest digest;
  idr::RuntimeVariant variant;
};

llvm::ArrayRef<BuiltArchive> builtArchives();

} // namespace idr::driver

#endif // IDR_DRIVER_BUILTRUNTIME_H
