// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Runtime handle table and standard stream constants.
#ifndef IDR_IR_GENERATED_HANDLES_H_INC
#define IDR_IR_GENERATED_HANDLES_H_INC

#include "Tables/Enum.h"
#include <array>
#include <cstddef>
#include <cstdint>
#include <string_view>

// the handles a program holds without opening one

namespace idr::handles {

// a standard stream, whose handle is its place among them
enum class StandardStream : std::uint8_t {
  // standard input, which the program reads
  Input,
  // standard output, which the program writes
  Output,
  // standard error, where the program writes what went wrong
  Error,
};


} // namespace idr::handles

namespace idr {

template <>
struct EnumTraits<::idr::handles::StandardStream> {
  static constexpr std::size_t count = 3;
  static constexpr std::array<std::string_view, 3> names{{"input", "output", "error"}};
};


} // namespace idr

namespace idr::handles {

// the handle that numbers no slot, every bit set
inline constexpr std::int64_t nullHandle = -1;


} // namespace idr::handles


#endif // IDR_IR_GENERATED_HANDLES_H_INC
