// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#pragma once
#import <Foundation/Foundation.h>
#include "Plan.h"

#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstring>

namespace idris::ml::array {

// A compiled launch is closed over the original files and scalar arguments.
// The session may share physical storage but must retain every argument slot.
inline NSDictionary* object(id x) {
  return [x isKindOfClass:NSDictionary.class] ? x : nil;
}

inline NSArray* list(id x) {
  return [x isKindOfClass:NSArray.class] ? x : nil;
}

inline std::string text(id x) {
  if (![x isKindOfClass:NSString.class]) return {};
  NSString* s = x;
  return {s.UTF8String, [s lengthOfBytesUsingEncoding:NSUTF8StringEncoding]};
}

inline std::optional<bool> boolean(id x) {
  if (![x isKindOfClass:NSNumber.class] ||
      CFGetTypeID((__bridge CFTypeRef)x) != CFBooleanGetTypeID()) return {};
  return [x boolValue];
}

// Foundation will otherwise coerce fractions, booleans and strings to integers.
inline std::optional<uint64_t> natural(id x) {
  if (![x isKindOfClass:NSNumber.class] || boolean(x).has_value()) return {};
  NSNumber* n = x;
  if (!std::strchr("iqIQ", n.objCType[0])) return {};
  const std::string_view digits(n.stringValue.UTF8String);
  uint64_t v = 0;
  const auto end = digits.data() + digits.size();
  const auto r = std::from_chars(digits.data(), end, v);
  if (r.ec != std::errc{} || r.ptr != end || v > INT64_MAX) return {};
  return v;
}

template<size_t N>
inline std::optional<std::array<uint64_t, N>> dimensions(id x) {
  NSArray* xs = list(x);
  if (xs.count != N) return {};
  std::array<uint64_t, N> values;
  for (size_t i = 0; i < N; ++i) {
    const auto n = natural(xs[i]);
    if (!n) return {};
    values[i] = *n;
  }
  return values;
}

inline std::optional<ArithContract> arithmetic(NSDictionary* p) {
  const auto mode = parseArithContract(text(p[@"mode"]));
  if (!mode) return {};
  const bool relaxed = *mode == ArithContract::RelaxedMma;
  if (boolean(p[@"allowFma"]) != (relaxed || *mode == ArithContract::ContractOnly) ||
      boolean(p[@"allowReassoc"]) != (relaxed || *mode == ArithContract::ReassocOnly)) return {};
  for (NSString* flag in @[@"allowApproxMath", @"allowScaleFactoring", @"allowAccumWidening"]) {
    const auto enabled = boolean(p[flag]);
    if (!enabled || (*enabled && !relaxed)) return {};
  }
  return mode;
}

struct Slot {
  const char* name;
  const char* role;
  uint64_t rows, cols;
  DType type;
};

// Check argument order and extents before interpreting lengths from disk.
// The view span itself is checked with overflow detection by finalize().
inline std::vector<Slot> signature(const std::string& name, NSDictionary* op,
                                   uint64_t m, DType storage) {
  const auto kind = text(op[@"kind"]);
  const auto n = natural(op[@"n"]), k = natural(op[@"k"]);
  constexpr auto f = DType::F32;
  if (kind == "project" && n && k &&
      (name == "projection" || (name == "gram" && m == *n && storage == f)))
    return {{"lhs", "lhs_input", m, *k, storage}, {"rhs", "rhs_weight", *k, *n, storage},
            {"out", "output", m, *n, f}};
  if (storage != f) return {};
  if (name == "scale" && kind == "scale" && n)
    return {{"input", "map_input", m, *n, f}, {"out", "output", m, *n, f}};
  if (name == "row_sum" && kind == "row_reduce" && k && text(op[@"reduce"]) == "sum") {
    const Slot input{"input", "reduce_input", m, *k, f};
    const Slot raw{"out", "output", m, 1, f}, scaled{"scaled", "output", m, 1, f};
    if (!op[@"outputs"]) return {input, raw};
    if (text(op[@"outputs"]) == "both") return {input, raw, scaled};
    if (text(op[@"outputs"]) == "scaled") return {input, scaled};
  }
  if (name == "weighted_rows" && kind == name) {
    const auto entries = natural(op[@"entries"]), samples = natural(op[@"samples"]);
    if (entries && samples)
      return {{"offsets", "offsets", m + 1, 1, DType::I64},
              {"indices", "indices", *entries, 1, DType::I64},
              {"weights", "rhs_weight", *entries, 1, f},
              {"samples", "reduce_input", *samples, 1, f}, {"out", "output", m, 1, f}};
  }
  return {};
}

inline std::expected<ValidatedPlan, PlanError> read(const std::filesystem::path& path) {
  auto error = [](std::string what, ErrorRule why = ErrorRule::InvalidLayout) {
    return std::unexpected(PlanError{std::move(what), "Array.Device", why,
        "Use one complete Metal artifact directory from compileArray"});
  };
  NSData* bytes = [NSData dataWithContentsOfFile:[NSString stringWithUTF8String:path.c_str()]];
  NSDictionary* root = bytes ? object([NSJSONSerialization JSONObjectWithData:bytes
                                                      options:0 error:nullptr]) : nil;
  NSDictionary* operation = object(root[@"operation"]);
  NSDictionary* op = object(operation[@"op"]);
  NSArray* bindings = list(operation[@"bindings"]);
  NSArray* args = list(root[@"args"]);
  const auto rows = natural(op[@"m"]);
  if (!root || !bindings || !args || !rows) return error("invalid array manifest", ErrorRule::ParseSyntax);
  ExecutionPlan plan;
  plan.profile = metalProfile(text(root[@"profile"]));
  if (!plan.profile || text(operation[@"target"]) != text(root[@"profile"]))
    return error("expected the compiled Metal target", ErrorRule::DeviceUnsupported);
  plan.name = text(operation[@"planName"]);
  NSDictionary* prec = object(operation[@"precision"]);
  const auto storage = parseDType(text(prec[@"storage"]));
  const auto policy = arithmetic(object(operation[@"arithPolicy"]));
  if (!storage || (*storage != DType::F32 && *storage != DType::F16 && *storage != DType::BF16) ||
      !policy || ((plan.name != "projection" && plan.name != "row_sum") &&
                  *policy != ArithContract::StrictOrder)) return error("unsupported array arithmetic");
  for (NSString* stage in @[@"decode", @"mul", @"accum", @"output"])
    if (text(prec[stage]) != "f32") return error("expected F32 decode, multiply, accumulation and output");
  const auto slots = signature(plan.name, op, *rows, *storage);
  if (slots.empty() || slots.size() != bindings.count) return error("invalid array signature");
  if (args.count > 1 || (args.count && natural(args[0]) != rows))
    return error("row argument differs from the checked extent", ErrorRule::BindingConflict);

  const bool empty = slots.back().rows == 0 || slots.back().cols == 0;
  NSArray* align = list(root[@"alignBytes"]);
  KernelSpec kernel;
  if (empty) {
    if (boolean(root[@"empty"]) != true || root[@"grid"] || root[@"block"] || root[@"alignBytes"] ||
        root[@"simdWidth"] || root[@"scratch"])
      return error("empty result must have no launch");
  } else {
    const auto grid = dimensions<3>(root[@"grid"]), block = dimensions<3>(root[@"block"]);
    const auto width = natural(root[@"simdWidth"]), scratch = natural(root[@"scratch"]);
    const auto axis = [](uint64_t d) { return d && d <= UINT32_MAX; };
    if (root[@"empty"] || !grid || !block || !width || !axis(*width) || !scratch ||
        !std::ranges::all_of(*grid, axis) || !std::ranges::all_of(*block, axis))
      return error("invalid compiled launch");
    if (align.count != bindings.count + args.count ||
        (args.count && natural(align.lastObject) != sizeof(int64_t)))
      return error("incomplete argument alignment", ErrorRule::InvalidAlignment);
    kernel.id = kernel.entry_name = plan.name;
    kernel.msl_source_path = (path.parent_path() / "kernel.metal").string();
    kernel.arith_contract = *policy;
    kernel.schedule_id = text(root[@"profile"]);
    kernel.shape_class = args.count ? "runtime_rows" : "static_rows";
    kernel.grid_x = GridAxisRule::makeConst((*grid)[0]);
    kernel.grid_y = GridAxisRule::makeConst((*grid)[1]);
    kernel.grid_z = GridAxisRule::makeConst((*grid)[2]);
    kernel.tg_x = static_cast<uint32_t>((*block)[0]);
    kernel.tg_y = static_cast<uint32_t>((*block)[1]);
    kernel.tg_z = static_cast<uint32_t>((*block)[2]);
    kernel.launch_abi = ArrayLaunch{static_cast<uint32_t>(*width), *scratch};
  }

  NSMutableDictionary* aliases = [NSMutableDictionary dictionary];
  for (ViewIdx i = 0; i < slots.size(); ++i) {
    const Slot& s = slots[i];
    NSDictionary* b = object(bindings[i]);
    const auto shape = dimensions<2>(b[@"shape"]), strides = dimensions<2>(b[@"strides"]);
    const auto offset = natural(b[@"offset"]), idNum = natural(b[@"backingId"]);
    const auto size = natural(b[@"backingBytes"]), count = natural(b[@"backingElems"]);
    const uint64_t unit = dtypeInfo(s.type).elem_bytes;
    const auto orientation = text(b[@"orientation"]);
    if (!shape || (*shape)[0] != s.rows || (*shape)[1] != s.cols || !strides || !offset || !idNum ||
        !size || !count || *size % unit || *size / unit != *count || *offset > *count ||
        text(b[@"slot"]) != s.name || text(b[@"role"]) != s.role || parseDType(text(b[@"dtype"])) != s.type ||
        (orientation != "row_major" && orientation != "transposed") ||
        text(b[@"packing"]) != "keep_strided" || natural(b[@"extraPackBytes"]) != 0)
      return error(std::string("invalid binding ") + s.name);
    const auto alignment = empty ? unit : natural(align[i]).value_or(0);
    if (!std::has_single_bit(alignment) || alignment < unit)
      return error(std::string("invalid alignment for ") + s.name, ErrorRule::InvalidAlignment);
    const auto placement = text(b[@"placement"]);
    const bool output = std::string_view(s.role) == "output";
    const bool dense = *offset == 0 && (*strides)[0] == s.cols && (*strides)[1] == 1;
    const bool transpose = *offset == 0 && (*strides)[0] == 1 && (*strides)[1] == s.rows;
    const bool tied = plan.name == "gram" && i == 1;
    AllocIdx a = static_cast<AllocIdx>(plan.allocations.size());
    if (output) {
      if (placement != "caller_output" || *idNum != 0 || orientation != "row_major" || !dense ||
          (s.cols ? (*count % s.cols || *count / s.cols != s.rows) : *count != 0))
        return error("expected a fresh contiguous result");
      plan.allocations.push_back({s.name, BufferRole::CallerOutput, *size, alignment, ZeroInit{}});
    } else {
      if (placement != "caller_input" && placement != "resident_read_only")
        return error("expected an immutable input");
      if ((plan.name == "weighted_rows" && (!dense || *count != s.rows)) ||
          ((plan.name == "gram" || plan.name == "projection") &&
              !(orientation == "transposed" ? i == 1 && transpose : dense)) ||
          (tied && !transpose)) return error("invalid input strides");
      const auto role = placement == "resident_read_only" ? BufferRole::ReadOnlyWeight : BufferRole::CallerInput;
      const auto key = std::to_string(*idNum);
      if (tied) {
        a = 0;
        auto& first = plan.allocations.front();
        if (first.id != key || first.role != role || first.byte_size != *size ||
            plan.views.front().transposed == (orientation == "transposed"))
          return error("Gram views must share the same backing");
        first.alignment = std::max(first.alignment, alignment);
      } else {
        plan.allocations.push_back({key, role, *size, alignment, CallerSupplied{}});
      }
      if (*idNum) {
        NSNumber* identity = @(*idNum);
        if (!aliases[identity]) aliases[identity] = [NSMutableArray array];
        [aliases[identity] addObject:b[@"slot"]];
      }
    }
    plan.views.push_back({s.name, a, s.type, s.rows, s.cols, (*strides)[0],
                          (*strides)[1], *offset * unit, orientation == "transposed"});
    kernel.bindings.push_back({i, BufferArg{i, output ? BindingAccess::WriteOnly : BindingAccess::ReadOnly}});
  }
  NSArray* groups = list(operation[@"aliasGroups"]);
  if (!groups || groups.count != aliases.count) return error("incomplete alias groups");
  for (id entry in groups) {
    NSDictionary* group = object(entry);
    const auto key = natural(group[@"backingId"]);
    if (!key || ![aliases[@(*key)] isEqual:group[@"bindings"]]) return error("inconsistent alias group");
    [aliases removeObjectForKey:@(*key)];
  }
  if (!empty) {
    if (args.count) kernel.bindings.push_back({static_cast<uint32_t>(slots.size()),
                                             ScalarConstArg{static_cast<int64_t>(*rows)}});
    plan.kernels.push_back(std::move(kernel));
  }
  return ValidatedPlan::finalize(std::move(plan));
}

// Indirect reads depend on the file contents, even after all spans are proven.
inline bool validIndices(const ValidatedPlan& p, AllocIdx a, std::span<const uint8_t> data) {
  if (p.name() != "weighted_rows" || p.views()[a].dtype != DType::I64) return true;
  const bool offsets = p.views()[a].id == "offsets";
  const uint64_t limit = p.views()[offsets ? 1u : 3u].rows;
  uint64_t prev = 0;
  for (size_t i = 0; i < data.size(); i += sizeof(uint64_t)) {
    uint64_t x;
    std::memcpy(&x, data.data() + i, sizeof(x));
    if (offsets ? ((i == 0 && x) || x < prev || x > limit) : x >= limit) return false;
    prev = x;
  }
  return !offsets || prev == limit;
}

}  // namespace idris::ml::array
