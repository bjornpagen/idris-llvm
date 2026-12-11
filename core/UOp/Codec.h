// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Canonical UIR/UIRM binary wire codecs, ASCII printer, and iterative verifiers.
#ifndef IDR_UOP_CODEC_H
#define IDR_UOP_CODEC_H

#include "UOp/Graph.h"

#include <optional>
#include <span>
#include <string>
#include <vector>

namespace idr {

std::vector<uint8_t> encodeFn(const FnGraph &fg);
Result<FnGraph> decodeFn(std::span<const uint8_t> bytes);

std::vector<uint8_t> encodeModule(const UIRModule &mod);
Result<UIRModule> decodeModule(std::span<const uint8_t> bytes);
Result<UIRModule> decodeAnyUIR(std::span<const uint8_t> bytes);

std::string printFn(const FnGraph &fg);
std::string printModule(const UIRModule &mod);

std::optional<std::string> verifyFn(const FnGraph &fg, Phase ph, const UIRModule *mod = nullptr);
std::optional<std::string> verifyModule(const UIRModule &mod, Phase ph);
std::optional<std::string> verifyPerceus(const FnGraph &fg, const UIRModule *mod = nullptr);

} // namespace idr

#endif // IDR_UOP_CODEC_H
