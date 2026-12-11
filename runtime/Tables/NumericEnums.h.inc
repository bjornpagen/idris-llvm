// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#ifndef IDRIS_RT_TABLES_NUMERIC_ENUMS_H_INC
#define IDRIS_RT_TABLES_NUMERIC_ENUMS_H_INC

namespace idr::numeric {

enum class Signedness : unsigned char { Signed = 0, Unsigned = 1 };
enum class Direction : unsigned char { Left = 0, Right = 1 };
enum class Part : unsigned char { Quotient = 0, Remainder = 1 };

} // namespace idr::numeric

#endif
