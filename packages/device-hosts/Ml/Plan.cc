// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Implementation of ExecutionPlan parsing, validation, DAG analysis,
// scratch workspace pooling, strict extent resolution, and safetensors header parsing.
#include "Plan.h"

#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>

#include <algorithm>
#include <bit>
#include <cassert>
#include <cerrno>
#include <charconv>
#include <cmath>
#include <cstring>
#include <fstream>
#include <limits>
#include <sstream>
#include <unordered_map>

namespace idris::ml {

namespace {

template <class... Ts>
struct Overloaded : Ts... {
  using Ts::operator()...;
};
template <class... Ts>
Overloaded(Ts...) -> Overloaded<Ts...>;

bool checkedAddU64(uint64_t a, uint64_t b, uint64_t& out) {
  if (a > std::numeric_limits<uint64_t>::max() - b) return false;
  out = a + b;
  return true;
}

bool checkedMulU64(uint64_t a, uint64_t b, uint64_t& out) {
  if (a != 0 && b > std::numeric_limits<uint64_t>::max() / a) return false;
  out = a * b;
  return true;
}

bool isPowerOfTwo(uint64_t v) { return v != 0u && (v & (v - 1u)) == 0u; }

bool parseU64Strict(std::string_view sv, uint64_t& out) {
  if (sv.empty()) return false;
  uint64_t v = 0;
  for (char c : sv) {
    if (c < '0' || c > '9') return false;
    const uint64_t d = static_cast<uint64_t>(c - '0');
    if (v > (std::numeric_limits<uint64_t>::max() - d) / 10u) return false;
    v = v * 10u + d;
  }
  out = v;
  return true;
}

bool parseI64Strict(std::string_view sv, int64_t& out) {
  if (sv.empty()) return false;
  int64_t v = 0;
  const auto res = std::from_chars(sv.data(), sv.data() + sv.size(), v);
  if (res.ec != std::errc{} || res.ptr != sv.data() + sv.size()) return false;
  out = v;
  return true;
}

bool parseU32Strict(std::string_view sv, uint32_t& out) {
  uint64_t v = 0;
  if (!parseU64Strict(sv, v) || v > std::numeric_limits<uint32_t>::max()) {
    return false;
  }
  out = static_cast<uint32_t>(v);
  return true;
}

bool parseF32Strict(std::string_view sv, float& out) {
  if (sv.empty()) return false;
  std::string tmp(sv);
  char* end = nullptr;
  errno = 0;
  const float v = std::strtof(tmp.c_str(), &end);
  if (errno != 0 || end != tmp.c_str() + tmp.size() || !std::isfinite(v)) {
    return false;
  }
  out = v;
  return true;
}

std::string_view trimView(std::string_view sv) {
  while (!sv.empty() &&
         (sv.front() == ' ' || sv.front() == '\t' || sv.front() == '\r')) {
    sv.remove_prefix(1);
  }
  while (!sv.empty() &&
         (sv.back() == ' ' || sv.back() == '\t' || sv.back() == '\r')) {
    sv.remove_suffix(1);
  }
  return sv;
}

std::vector<std::string_view> splitChar(std::string_view sv, char delim) {
  std::vector<std::string_view> parts;
  size_t pos = 0;
  while (true) {
    const size_t next = sv.find(delim, pos);
    if (next == std::string_view::npos) {
      parts.push_back(sv.substr(pos));
      break;
    }
    parts.push_back(sv.substr(pos, next - pos));
    pos = next + 1u;
  }
  return parts;
}

bool preadAll(int fd, void* dst, size_t nbytes, uint64_t offset, int& err_out) {
  auto* out = static_cast<uint8_t*>(dst);
  size_t done = 0;
  while (done < nbytes) {
    const ssize_t got =
        ::pread(fd, out + done, nbytes - done,
                static_cast<off_t>(offset + static_cast<uint64_t>(done)));
    if (got < 0) {
      if (errno == EINTR) continue;
      err_out = errno;
      return false;
    }
    if (got == 0) {
      err_out = EIO;
      return false;
    }
    done += static_cast<size_t>(got);
  }
  return true;
}

std::optional<DType> parseSafetensorsDType(std::string_view sv) {
  if (sv == "BF16") return DType::BF16;
  if (sv == "F16") return DType::F16;
  if (sv == "F32") return DType::F32;
  if (sv == "F64") return DType::F64;
  if (sv == "I64") return DType::I64;
  if (sv == "I32") return DType::I32;
  if (sv == "U8") return DType::U8;
  return std::nullopt;
}

// Iterative minimal JSON reader for safetensors headers. Avoids any third-party
// JSON library and uses explicit depth tracking so deeply nested inputs never
// recurse on the call stack.
struct JsonCursor {
  std::string_view src;
  size_t pos = 0;

  void skipWs() {
    while (pos < src.size() && (src[pos] == ' ' || src[pos] == '\t' ||
                                src[pos] == '\n' || src[pos] == '\r')) {
      ++pos;
    }
  }

  bool consume(char ch) {
    skipWs();
    if (pos < src.size() && src[pos] == ch) {
      ++pos;
      return true;
    }
    return false;
  }

  std::optional<std::string> parseString() {
    skipWs();
    if (pos >= src.size() || src[pos] != '"') return std::nullopt;
    ++pos;
    std::string out;
    while (pos < src.size()) {
      const char c = src[pos++];
      if (c == '"') return out;
      if (c == '\\') {
        if (pos >= src.size()) return std::nullopt;
        const char esc = src[pos++];
        switch (esc) {
          case '"':  out.push_back('"'); break;
          case '\\': out.push_back('\\'); break;
          case '/':  out.push_back('/'); break;
          case 'b':  out.push_back('\b'); break;
          case 'f':  out.push_back('\f'); break;
          case 'n':  out.push_back('\n'); break;
          case 'r':  out.push_back('\r'); break;
          case 't':  out.push_back('\t'); break;
          default:   out.push_back(esc); break;
        }
      } else {
        out.push_back(c);
      }
    }
    return std::nullopt;
  }

  std::optional<uint64_t> parseU64() {
    skipWs();
    const size_t start = pos;
    while (pos < src.size() && src[pos] >= '0' && src[pos] <= '9') ++pos;
    if (pos == start) return std::nullopt;
    uint64_t v = 0;
    if (!parseU64Strict(src.substr(start, pos - start), v)) return std::nullopt;
    return v;
  }

  bool skipValue() {
    skipWs();
    if (pos >= src.size()) return false;
    const char first = src[pos];
    if (first == '"') {
      return parseString().has_value();
    }
    if (first != '{' && first != '[') {
      while (pos < src.size() && src[pos] != ',' && src[pos] != '}' &&
             src[pos] != ']' && src[pos] != ' ' && src[pos] != '\n' &&
             src[pos] != '\r' && src[pos] != '\t') {
        ++pos;
      }
      return true;
    }
    size_t depth = 0;
    while (pos < src.size()) {
      const char c = src[pos];
      if (c == '"') {
        if (!parseString().has_value()) return false;
        continue;
      }
      ++pos;
      if (c == '{' || c == '[') {
        ++depth;
      } else if (c == '}' || c == ']') {
        if (depth == 0) return false;
        --depth;
        if (depth == 0) return true;
      }
    }
    return false;
  }
};

std::string buildViewLayoutSig(const ViewSpec& v) {
  std::ostringstream os;
  os << dtypeInfo(v.dtype).name << ':' << v.rows << 'x' << v.cols << ":s"
     << v.row_stride_elems << ',' << v.col_stride_elems << ":off"
     << v.byte_offset << ':' << (v.transposed ? 'T' : 'N');
  return os.str();
}

std::string formatScalarValueForSig(const ScalarValue& val) {
  return std::visit(
      Overloaded{
          [](uint32_t x) { return "u32=" + std::to_string(x); },
          [](uint64_t x) { return "u64=" + std::to_string(x); },
          [](int64_t x) { return "i64=" + std::to_string(x); },
          [](float x) {
            const uint32_t bits = std::bit_cast<uint32_t>(x);
            return "f32bits=" + std::to_string(bits);
          },
      },
      val);
}

bool isWritableRole(BufferRole r) {
  switch (r) {
    case BufferRole::ReadOnlyWeight:
    case BufferRole::CallerInput:
      return false;
    case BufferRole::MutableState:
    case BufferRole::CallerOutput:
    case BufferRole::ScratchWorkspace:
      return true;
  }
}

bool bitsetGet(const std::vector<uint64_t>& bits, size_t words_per_row,
               size_t row, size_t col) {
  const size_t idx = row * words_per_row + (col >> 6u);
  return ((bits[idx] >> (col & 63u)) & uint64_t{1}) != 0u;
}

void bitsetSet(std::vector<uint64_t>& bits, size_t words_per_row, size_t row,
               size_t col) {
  const size_t idx = row * words_per_row + (col >> 6u);
  bits[idx] |= (uint64_t{1} << (col & 63u));
}

bool allReach(const std::vector<KernelIdx>& lhs,
              const std::vector<KernelIdx>& rhs,
              const std::vector<uint64_t>& reach_bits, size_t words_per_row) {
  if (lhs.empty() || rhs.empty()) return false;
  for (KernelIdx u : lhs) {
    for (KernelIdx v : rhs) {
      if (u == v || !bitsetGet(reach_bits, words_per_row, u, v)) return false;
    }
  }
  return true;
}

std::expected<uint32_t, PlanError> evalAxis(
    const GridAxisRule& rule, uint32_t tg_dim, const ValidatedPlan& plan,
    const ExtentValues& extents, const std::string& kernel_id,
    std::string_view axis_name) {
  constexpr uint64_t kMaxU32 = std::numeric_limits<uint32_t>::max();
  assert(tg_dim > 0u);
  return std::visit(
      Overloaded{
          [&](const GridAxisRule::Unresolved&)
              -> std::expected<uint32_t, PlanError> {
            return std::unexpected(PlanError{
                "unresolved grid axis rule",
                kernel_id + "." + std::string(axis_name),
                ErrorRule::UnresolvedExtent,
                "replace unresolved axis with const:<N> or extent:<name>:div:<D>",
            });
          },
          [&](const GridAxisRule::Const& c)
              -> std::expected<uint32_t, PlanError> {
            if (c.value == 0u) return uint32_t{0u};
            if (c.value > kMaxU32 || c.value > kMaxU32 / tg_dim) {
              return std::unexpected(PlanError{
                  "constant grid axis overflows uint32 launch geometry",
                  kernel_id + "." + std::string(axis_name),
                  ErrorRule::OverflowExtent,
                  "ensure grid_dim <= UINT32_MAX and grid_dim * tg_dim <= UINT32_MAX",
              });
            }
            return static_cast<uint32_t>(c.value);
          },
          [&](const GridAxisRule::CeilDivExtent& cd)
              -> std::expected<uint32_t, PlanError> {
            if (cd.divisor == 0u) {
              return std::unexpected(PlanError{
                  "grid axis divisor is zero",
                  kernel_id + "." + std::string(axis_name),
                  ErrorRule::InvalidDivisor,
                  "provide a positive integer tile divisor >= 1",
              });
            }
            const std::string& ext_name = plan.extentNames()[cd.extent_idx];
            if (cd.extent_idx >= extents.values.size() ||
                !extents.values[cd.extent_idx].has_value()) {
              return std::unexpected(PlanError{
                  "missing runtime extent '" + ext_name + "'",
                  kernel_id + "." + std::string(axis_name),
                  ErrorRule::MissingExtent,
                  "supply a non-negative value for extent '" + ext_name + "'",
              });
            }
            const int64_t raw = *extents.values[cd.extent_idx];
            if (raw < 0) {
              return std::unexpected(PlanError{
                  "negative runtime extent '" + ext_name + "' = " +
                      std::to_string(raw),
                  kernel_id + "." + std::string(axis_name),
                  ErrorRule::NegativeExtent,
                  "pass a non-negative integer extent (>= 0)",
              });
            }
            if (raw == 0) return uint32_t{0u};
            const uint64_t uval = static_cast<uint64_t>(raw);
            if (uval > kMaxU32) {
              return std::unexpected(PlanError{
                  "runtime extent '" + ext_name + "' exceeds uint32 grid bound",
                  kernel_id + "." + std::string(axis_name),
                  ErrorRule::OverflowExtent,
                  "keep grid extent within uint32 range",
              });
            }
            const uint64_t grid = 1u + (uval - 1u) / cd.divisor;
            if (grid > kMaxU32 || grid > kMaxU32 / tg_dim) {
              return std::unexpected(PlanError{
                  "resolved grid * threadgroup overflows uint32",
                  kernel_id + "." + std::string(axis_name),
                  ErrorRule::OverflowExtent,
                  "reduce extent or split across multiple calls",
              });
            }
            return static_cast<uint32_t>(grid);
          },
      },
      rule.data);
}

std::expected<ScalarValue, PlanError> evalScalarExtent(
    const ScalarExtentArg& arg, const ValidatedPlan& plan,
    const ExtentValues& extents, const std::string& kernel_id, uint32_t slot) {
  const std::string& ext_name = plan.extentNames()[arg.extent_idx];
  const std::string where =
      kernel_id + ".slot[" + std::to_string(slot) + "](" + ext_name + ")";
  if (arg.extent_idx >= extents.values.size() ||
      !extents.values[arg.extent_idx].has_value()) {
    return std::unexpected(PlanError{
        "missing runtime extent '" + ext_name + "' for scalar argument",
        where,
        ErrorRule::MissingExtent,
        "supply extent '" + ext_name + "' in ExtentValues before execution",
    });
  }
  const int64_t raw = *extents.values[arg.extent_idx];
  if (raw < 0) {
    return std::unexpected(PlanError{
        "negative runtime extent '" + ext_name + "' = " + std::to_string(raw),
        where,
        ErrorRule::NegativeExtent,
        "pass a non-negative integer extent (>= 0)",
    });
  }
  const uint64_t uval = static_cast<uint64_t>(raw);
  switch (arg.kind) {
    case ScalarKind::U32:
      if (uval > std::numeric_limits<uint32_t>::max()) {
        return std::unexpected(PlanError{
            "extent '" + ext_name + "' = " + std::to_string(raw) +
                " overflows u32 scalar slot",
            where,
            ErrorRule::OverflowExtent,
            "widen scalar binding to u64/i64 or bound extent <= UINT32_MAX",
        });
      }
      return ScalarValue{static_cast<uint32_t>(uval)};
    case ScalarKind::U64:
      return ScalarValue{uval};
    case ScalarKind::I64:
      return ScalarValue{raw};
    case ScalarKind::F32:
      return std::unexpected(PlanError{
          "cannot bind integer extent '" + ext_name + "' as f32 scalar",
          where,
          ErrorRule::InvalidLayout,
          "use u32, u64, or i64 for integer extent scalar bindings",
      });
  }
}

std::filesystem::path resolvePath(const std::filesystem::path& base_dir,
                                  std::string_view raw) {
  std::filesystem::path p(raw);
  if (p.is_absolute() || base_dir.empty()) return p;
  return base_dir / p;
}

}  // namespace

std::string formatError(const PlanError& err) {
  std::ostringstream os;
  os << "unsupported/error [why=" << errorRuleName(err.why)
     << "] where=" << err.where << " what=" << err.what
     << " guidance=" << err.guidance;
  return os.str();
}

std::optional<BufferRole> parseBufferRole(std::string_view sv) {
  if (sv == "readonly_weight") return BufferRole::ReadOnlyWeight;
  if (sv == "mutable_state") return BufferRole::MutableState;
  if (sv == "caller_input") return BufferRole::CallerInput;
  if (sv == "caller_output") return BufferRole::CallerOutput;
  if (sv == "scratch_workspace") return BufferRole::ScratchWorkspace;
  return std::nullopt;
}

std::optional<DType> parseDType(std::string_view sv) {
  if (sv == "f32") return DType::F32;
  if (sv == "f16") return DType::F16;
  if (sv == "bf16") return DType::BF16;
  if (sv == "f64") return DType::F64;
  if (sv == "i64") return DType::I64;
  if (sv == "i32") return DType::I32;
  if (sv == "u8") return DType::U8;
  return std::nullopt;
}

std::optional<ArithContract> parseArithContract(std::string_view sv) {
  if (sv == "strict_order") return ArithContract::StrictOrder;
  if (sv == "contract_only") return ArithContract::ContractOnly;
  if (sv == "reassoc_only") return ArithContract::ReassocOnly;
  if (sv == "relaxed_mma") return ArithContract::RelaxedMma;
  return std::nullopt;
}

std::optional<ScalarKind> parseScalarKind(std::string_view sv) {
  if (sv == "u32") return ScalarKind::U32;
  if (sv == "u64") return ScalarKind::U64;
  if (sv == "i64") return ScalarKind::I64;
  if (sv == "f32") return ScalarKind::F32;
  return std::nullopt;
}

std::optional<BindingAccess> parseBindingAccess(std::string_view sv) {
  if (sv == "r") return BindingAccess::ReadOnly;
  if (sv == "w") return BindingAccess::WriteOnly;
  if (sv == "rw") return BindingAccess::ReadWrite;
  return std::nullopt;
}

std::expected<SafetensorsTensorInfo, PlanError> inspectSafetensorsTensor(
    const std::filesystem::path& shard_path, std::string_view tensor_name) {
  const std::string path_str = shard_path.string();
  const int fd = ::open(path_str.c_str(), O_RDONLY);
  if (fd < 0) {
    return std::unexpected(PlanError{
        "cannot open safetensors shard: " + std::string(std::strerror(errno)),
        path_str,
        ErrorRule::SafetensorsIo,
        "verify shard path exists and is readable",
    });
  }

  struct FdGuard {
    int fd;
    ~FdGuard() {
      if (fd >= 0) ::close(fd);
    }
  } guard{fd};

  struct stat st{};
  if (::fstat(fd, &st) != 0 || st.st_size < 8) {
    return std::unexpected(PlanError{
        "invalid safetensors shard size (< 8 bytes)",
        path_str,
        ErrorRule::SafetensorsIo,
        "ensure the file is a valid safetensors shard",
    });
  }
  const uint64_t file_size = static_cast<uint64_t>(st.st_size);

  uint8_t hdr_len_bytes[8]{};
  int io_err = 0;
  if (!preadAll(fd, hdr_len_bytes, sizeof(hdr_len_bytes), 0u, io_err)) {
    return std::unexpected(PlanError{
        "failed reading 8-byte safetensors header length: " +
            std::string(std::strerror(io_err)),
        path_str,
        ErrorRule::SafetensorsIo,
        "check filesystem I/O health",
    });
  }

  uint64_t hdr_len = 0;
  for (size_t i = 0; i < 8u; ++i) {
    hdr_len |= (static_cast<uint64_t>(hdr_len_bytes[i]) << (i * 8u));
  }
  constexpr uint64_t kMaxHeaderBytes = 64u * 1024u * 1024u;
  if (hdr_len == 0u || hdr_len > kMaxHeaderBytes || hdr_len > file_size - 8u) {
    return std::unexpected(PlanError{
        "corrupt safetensors header length=" + std::to_string(hdr_len),
        path_str,
        ErrorRule::SafetensorsIo,
        "verify shard is a valid safetensors archive",
    });
  }

  std::string header(static_cast<size_t>(hdr_len), '\0');
  if (!preadAll(fd, header.data(), header.size(), 8u, io_err)) {
    return std::unexpected(PlanError{
        "failed reading safetensors JSON header: " +
            std::string(std::strerror(io_err)),
        path_str,
        ErrorRule::SafetensorsIo,
        "check shard readability",
    });
  }

  JsonCursor cur{header, 0u};
  if (!cur.consume('{')) {
    return std::unexpected(PlanError{
        "safetensors JSON header does not start with '{'",
        path_str,
        ErrorRule::SafetensorsIo,
        "verify shard JSON header integrity",
    });
  }

  const uint64_t data_base = 8u + hdr_len;
  while (true) {
    cur.skipWs();
    if (cur.consume('}')) break;
    const auto key = cur.parseString();
    if (!key || !cur.consume(':')) {
      return std::unexpected(PlanError{
          "malformed key in safetensors JSON header",
          path_str,
          ErrorRule::SafetensorsIo,
          "verify shard JSON header syntax",
      });
    }

    if (*key == tensor_name) {
      if (!cur.consume('{')) {
        return std::unexpected(PlanError{
            "tensor metadata entry is not a JSON object",
            path_str + "#" + std::string(tensor_name),
            ErrorRule::SafetensorsIo,
            "verify safetensors tensor metadata",
        });
      }
      std::optional<DType> dt;
      std::vector<uint64_t> shape;
      bool has_shape = false;
      bool has_offsets = false;
      uint64_t rel_begin = 0;
      uint64_t rel_end = 0;

      while (true) {
        cur.skipWs();
        if (cur.consume('}')) break;
        const auto field = cur.parseString();
        if (!field || !cur.consume(':')) {
          return std::unexpected(PlanError{
              "malformed field in safetensors tensor entry",
              path_str + "#" + std::string(tensor_name),
              ErrorRule::SafetensorsIo,
              "verify safetensors metadata JSON",
          });
        }
        if (*field == "dtype") {
          const auto ds = cur.parseString();
          if (!ds) {
            return std::unexpected(PlanError{
                "missing dtype string in safetensors metadata",
                path_str + "#" + std::string(tensor_name),
                ErrorRule::SafetensorsIo,
                "verify safetensors dtype field",
            });
          }
          dt = parseSafetensorsDType(*ds);
          if (!dt) {
            return std::unexpected(PlanError{
                "unsupported safetensors dtype '" + *ds + "'",
                path_str + "#" + std::string(tensor_name),
                ErrorRule::SafetensorsIo,
                "use BF16, F16, F32, F64, I64, I32, or U8",
            });
          }
        } else if (*field == "shape") {
          if (!cur.consume('[')) {
            return std::unexpected(PlanError{
                "expected '[' for safetensors shape",
                path_str + "#" + std::string(tensor_name),
                ErrorRule::SafetensorsIo,
                "verify safetensors shape array",
            });
          }
          has_shape = true;
          while (true) {
            cur.skipWs();
            if (cur.consume(']')) break;
            const auto dim = cur.parseU64();
            if (!dim) {
              return std::unexpected(PlanError{
                  "invalid integer in safetensors shape",
                  path_str + "#" + std::string(tensor_name),
                  ErrorRule::SafetensorsIo,
                  "verify safetensors shape integers",
              });
            }
            shape.push_back(*dim);
            cur.skipWs();
            if (cur.consume(',')) continue;
            if (cur.consume(']')) break;
            return std::unexpected(PlanError{
                "malformed safetensors shape delimiter",
                path_str + "#" + std::string(tensor_name),
                ErrorRule::SafetensorsIo,
                "verify safetensors shape JSON",
            });
          }
        } else if (*field == "data_offsets") {
          if (!cur.consume('[')) {
            return std::unexpected(PlanError{
                "expected '[' for safetensors data_offsets",
                path_str + "#" + std::string(tensor_name),
                ErrorRule::SafetensorsIo,
                "verify safetensors data_offsets pair",
            });
          }
          const auto b = cur.parseU64();
          if (!b || !cur.consume(',')) {
            return std::unexpected(PlanError{
                "malformed begin offset in data_offsets",
                path_str + "#" + std::string(tensor_name),
                ErrorRule::SafetensorsIo,
                "verify safetensors data_offsets",
            });
          }
          const auto e = cur.parseU64();
          if (!e || !cur.consume(']')) {
            return std::unexpected(PlanError{
                "malformed end offset in data_offsets",
                path_str + "#" + std::string(tensor_name),
                ErrorRule::SafetensorsIo,
                "verify safetensors data_offsets",
            });
          }
          rel_begin = *b;
          rel_end = *e;
          has_offsets = true;
        } else {
          if (!cur.skipValue()) {
            return std::unexpected(PlanError{
                "failed skipping unknown field in tensor metadata",
                path_str + "#" + std::string(tensor_name),
                ErrorRule::SafetensorsIo,
                "verify safetensors metadata JSON",
            });
          }
        }
        cur.skipWs();
        if (cur.consume(',')) continue;
        if (cur.consume('}')) break;
        return std::unexpected(PlanError{
            "expected ',' or '}' in safetensors tensor metadata",
            path_str + "#" + std::string(tensor_name),
            ErrorRule::SafetensorsIo,
            "verify safetensors metadata JSON",
        });
      }

      if (!dt || !has_shape || !has_offsets || rel_begin > rel_end) {
        return std::unexpected(PlanError{
            "incomplete or invalid safetensors tensor metadata",
            path_str + "#" + std::string(tensor_name),
            ErrorRule::SafetensorsIo,
            "ensure dtype, shape, and valid data_offsets exist",
        });
      }

      uint64_t abs_begin = 0;
      uint64_t abs_end = 0;
      if (!checkedAddU64(data_base, rel_begin, abs_begin) ||
          !checkedAddU64(data_base, rel_end, abs_end) ||
          abs_end > file_size) {
        return std::unexpected(PlanError{
            "safetensors tensor offsets exceed shard file size",
            path_str + "#" + std::string(tensor_name),
            ErrorRule::SafetensorsIo,
            "verify shard file is not truncated",
        });
      }

      uint64_t elems = 1u;
      for (uint64_t d : shape) {
        if (!checkedMulU64(elems, d, elems)) {
          return std::unexpected(PlanError{
              "safetensors tensor shape product overflows uint64",
              path_str + "#" + std::string(tensor_name),
              ErrorRule::OverflowExtent,
              "check tensor shape metadata",
          });
        }
      }
      uint64_t expected_bytes = 0;
      if (!checkedMulU64(elems, dtypeInfo(*dt).elem_bytes, expected_bytes) ||
          expected_bytes != (rel_end - rel_begin)) {
        return std::unexpected(PlanError{
            "safetensors byte span does not match shape * elem_bytes",
            path_str + "#" + std::string(tensor_name),
            ErrorRule::InvalidLayout,
            "verify tensor shape and dtype against data_offsets",
        });
      }

      SafetensorsTensorInfo info;
      info.tensor_name = std::string(tensor_name);
      info.dtype = *dt;
      info.shape = std::move(shape);
      info.file_offset = abs_begin;
      info.byte_length = rel_end - rel_begin;
      info.file_size = file_size;
      return info;
    }

    if (!cur.skipValue()) {
      return std::unexpected(PlanError{
          "malformed value while scanning safetensors header",
          path_str,
          ErrorRule::SafetensorsIo,
          "verify shard JSON header integrity",
      });
    }
    cur.skipWs();
    if (cur.consume(',')) continue;
    if (cur.consume('}')) break;
    return std::unexpected(PlanError{
        "expected ',' or '}' in safetensors top-level JSON",
        path_str,
        ErrorRule::SafetensorsIo,
        "verify shard JSON header integrity",
    });
  }

  return std::unexpected(PlanError{
      "tensor '" + std::string(tensor_name) + "' not found in shard header",
      path_str,
      ErrorRule::UnknownReference,
      "check model.safetensors.index.json for the shard owning this tensor",
  });
}

std::expected<ValidatedPlan, PlanError> ValidatedPlan::finalize(
    ExecutionPlan raw) {
  ValidatedPlan vp;
  vp.plan_ = std::move(raw);
  const auto& plan = vp.plan_;
  if (!plan.profile) {
    return std::unexpected(PlanError{"missing or invalid Metal profile", "plan",
        ErrorRule::DeviceUnsupported, "select metal-m2-max or metal-m5-ultra"});
  }

  // 1. Validate unique extent names.
  {
    std::unordered_map<std::string_view, ExtentIdx> seen;
    for (size_t i = 0; i < plan.extent_names.size(); ++i) {
      const std::string& nm = plan.extent_names[i];
      if (nm.empty()) {
        return std::unexpected(PlanError{
            "empty extent name",
            "extent[" + std::to_string(i) + "]",
            ErrorRule::ParseSyntax,
            "give every dynamic extent a non-empty identifier",
        });
      }
      if (!seen.emplace(nm, static_cast<ExtentIdx>(i)).second) {
        return std::unexpected(PlanError{
            "duplicate extent name '" + nm + "'",
            "extent." + nm,
            ErrorRule::DuplicateId,
            "declare each named extent once per plan",
        });
      }
    }
  }

  // 2. Validate allocations & iteratively resolve AliasOf chains to roots.
  const size_t n_allocs = plan.allocations.size();
  vp.resolved_allocs_.resize(n_allocs);
  {
    std::unordered_map<std::string_view, AllocIdx> seen;
    for (size_t i = 0; i < n_allocs; ++i) {
      const AllocSpec& a = plan.allocations[i];
      if (a.id.empty()) {
        return std::unexpected(PlanError{
            "empty allocation id",
            "alloc[" + std::to_string(i) + "]",
            ErrorRule::ParseSyntax,
            "give every allocation a unique id",
        });
      }
      if (!seen.emplace(a.id, static_cast<AllocIdx>(i)).second) {
        return std::unexpected(PlanError{
            "duplicate allocation id '" + a.id + "'",
            "alloc." + a.id,
            ErrorRule::DuplicateId,
            "ensure every allocation id is unique",
        });
      }
      if (!isPowerOfTwo(a.alignment)) {
        return std::unexpected(PlanError{
            "alignment " + std::to_string(a.alignment) + " is not a power of two",
            "alloc." + a.id,
            ErrorRule::InvalidAlignment,
            "specify a power-of-two byte alignment (e.g. 16, 256, 16384)",
        });
      }
      if (const auto* st = std::get_if<SafetensorsSlice>(&a.backing)) {
        if (st->file.empty() || st->bytes > a.byte_size) {
          return std::unexpected(PlanError{
              "safetensors slice exceeds allocation byte_size or has empty path",
              "alloc." + a.id,
              ErrorRule::InvalidLayout,
              "ensure slice bytes <= allocation byte_size and shard path is set",
          });
        }
      }
    }
  }

  for (size_t i = 0; i < n_allocs; ++i) {
    AllocIdx cur = static_cast<AllocIdx>(i);
    uint64_t total_off = 0;
    size_t steps = 0;
    bool is_alias = false;

    while (const auto* alias =
               std::get_if<AliasOf>(&plan.allocations[cur].backing)) {
      is_alias = true;
      if (alias->parent_alloc_idx >= n_allocs) {
        return std::unexpected(PlanError{
            "AliasOf references out-of-range parent allocation index",
            "alloc." + plan.allocations[cur].id,
            ErrorRule::UnknownReference,
            "reference an existing allocation id in AliasOf",
        });
      }
      const auto& parent = plan.allocations[alias->parent_alloc_idx];
      const auto& child = plan.allocations[cur];
      if (alias->byte_offset > parent.byte_size || child.byte_size > parent.byte_size - alias->byte_offset)
        return std::unexpected(PlanError{"alias exceeds immediate parent", child.id,
            ErrorRule::AliasOutOfBounds, "keep the entire view inside its parent allocation"});
      if (++steps > n_allocs) {
        return std::unexpected(PlanError{
            "cyclic AliasOf chain detected",
            "alloc." + plan.allocations[i].id,
            ErrorRule::AliasCycle,
            "ensure AliasOf references form an acyclic forest rooted in a physical allocation",
        });
      }
      uint64_t next_off = 0;
      if (!checkedAddU64(total_off, alias->byte_offset, next_off)) {
        return std::unexpected(PlanError{
            "AliasOf byte offset accumulation overflow",
            "alloc." + plan.allocations[i].id,
            ErrorRule::OverflowExtent,
            "use non-overflowing byte offsets in AliasOf chains",
        });
      }
      total_off = next_off;
      cur = alias->parent_alloc_idx;
    }

    const AllocSpec& leaf = plan.allocations[i];
    const AllocSpec& root = plan.allocations[cur];
    if (is_alias) {
      uint64_t end_off = 0;
      if (!checkedAddU64(total_off, leaf.byte_size, end_off) ||
          end_off > root.byte_size) {
        return std::unexpected(PlanError{
            "alias range [" + std::to_string(total_off) + ", +" +
                std::to_string(leaf.byte_size) + ") exceeds root '" + root.id +
                "' byte_size=" + std::to_string(root.byte_size),
            "alloc." + leaf.id,
            ErrorRule::AliasOutOfBounds,
            "keep alias offset + byte_size within parent allocation byte_size",
        });
      }
      if ((total_off % leaf.alignment) != 0u) {
        return std::unexpected(PlanError{
            "alias byte offset " + std::to_string(total_off) +
                " violates alignment " + std::to_string(leaf.alignment),
            "alloc." + leaf.id,
            ErrorRule::InvalidAlignment,
            "align alias byte offset to the allocation's alignment requirement",
        });
      }
      if (!isWritableRole(root.role) && isWritableRole(leaf.role)) {
        return std::unexpected(PlanError{
            "writable alias role '" + std::string(bufferRoleName(leaf.role)) +
                "' cannot alias immutable root '" + root.id + "'",
            "alloc." + leaf.id,
            ErrorRule::ReadOnlyWriteViolation,
            "keep caller inputs and weights read-only",
        });
      }
    }

    vp.resolved_allocs_[i] = ResolvedAlloc{
        .alloc_idx = static_cast<AllocIdx>(i),
        .root_alloc_idx = cur,
        .phys_buf_idx = 0u,
        .phys_byte_offset = total_off,
        .is_alias = is_alias,
    };
  }

  // 3. Validate views and precompute canonical view layout signatures.
  const size_t n_views = plan.views.size();
  vp.view_layout_sigs_.resize(n_views);
  {
    std::unordered_map<std::string_view, ViewIdx> seen;
    for (size_t i = 0; i < n_views; ++i) {
      const ViewSpec& v = plan.views[i];
      if (v.id.empty()) {
        return std::unexpected(PlanError{
            "empty view id",
            "view[" + std::to_string(i) + "]",
            ErrorRule::ParseSyntax,
            "give every view a unique id",
        });
      }
      if (!seen.emplace(v.id, static_cast<ViewIdx>(i)).second) {
        return std::unexpected(PlanError{
            "duplicate view id '" + v.id + "'",
            "view." + v.id,
            ErrorRule::DuplicateId,
            "ensure every view id is unique",
        });
      }
      if (v.alloc_idx >= n_allocs) {
        return std::unexpected(PlanError{
            "view references unknown allocation index",
            "view." + v.id,
            ErrorRule::UnknownReference,
            "bind views to declared allocations",
        });
      }
      const uint64_t elem_bytes = dtypeInfo(v.dtype).elem_bytes;
      if ((v.byte_offset % elem_bytes) != 0u) {
        return std::unexpected(PlanError{
            "view byte_offset " + std::to_string(v.byte_offset) +
                " is not aligned to dtype element size " +
                std::to_string(elem_bytes),
            "view." + v.id,
            ErrorRule::InvalidAlignment,
            "align view byte_offset to dtype element size",
        });
      }
      const uint64_t alloc_bytes = plan.allocations[v.alloc_idx].byte_size;
      if (v.byte_offset > alloc_bytes) {
        return std::unexpected(PlanError{
            "view byte_offset exceeds allocation byte_size",
            "view." + v.id,
            ErrorRule::InvalidLayout,
            "ensure view byte_offset <= allocation byte_size",
        });
      }
      if (v.rows > 0u && v.cols > 0u) {
        uint64_t r_span = 0;
        uint64_t c_span = 0;
        uint64_t elem_span = 0;
        uint64_t elem_count = 0;
        uint64_t byte_span = 0;
        uint64_t end_byte = 0;
        if (!checkedMulU64(v.rows - 1u, v.row_stride_elems, r_span) ||
            !checkedMulU64(v.cols - 1u, v.col_stride_elems, c_span) ||
            !checkedAddU64(r_span, c_span, elem_span) ||
            !checkedAddU64(elem_span, 1u, elem_count) ||
            !checkedMulU64(elem_count, elem_bytes, byte_span) ||
            !checkedAddU64(v.byte_offset, byte_span, end_byte) ||
            end_byte > alloc_bytes) {
          return std::unexpected(PlanError{
              "view extent/stride footprint exceeds backing allocation '" +
                  plan.allocations[v.alloc_idx].id + "' (alloc_bytes=" +
                  std::to_string(alloc_bytes) + ")",
              "view." + v.id,
              ErrorRule::InvalidLayout,
              "size backing allocation to cover byte_offset + max strided element",
          });
        }
      }
      vp.view_layout_sigs_[i] = buildViewLayoutSig(v);
    }
  }

  // 4. Validate kernels, bindings, grid rules, and precompute cache signatures.
  const size_t n_kernels = plan.kernels.size();
  vp.kernel_view_layout_sigs_.resize(n_kernels);
  vp.kernel_scalar_spec_sigs_.resize(n_kernels);
  {
    std::unordered_map<std::string_view, KernelIdx> seen;
    for (size_t i = 0; i < n_kernels; ++i) {
      const KernelSpec& k = plan.kernels[i];
      if (k.id.empty() || k.msl_source_path.empty() || k.entry_name.empty()) {
        return std::unexpected(PlanError{
            "kernel missing id, msl_source_path, or entry_name",
            "kernel[" + std::to_string(i) + "]",
            ErrorRule::ParseSyntax,
            "provide non-empty kernel id, MSL path, and entry function name",
        });
      }
      // Each distinct shader is frozen once, before this plan can escape.
      auto [src, fresh] = vp.sources_.try_emplace(k.msl_source_path);
      if (fresh) {
        std::ifstream input(k.msl_source_path, std::ios::binary | std::ios::ate);
        const std::streamoff n = input.tellg();
        if (n > 0) src->second.resize(static_cast<size_t>(n));
        if (n <= 0 || !input.seekg(0).read(src->second.data(), n) || input.peek() != EOF ||
            src->second.find('\0') != std::string::npos) {
          return std::unexpected(PlanError{"cannot freeze Metal shader source", "kernel." + k.id,
              ErrorRule::ShaderCompileFailed, "provide a complete nonempty MSL source file"});
        }
      }
      if (!seen.emplace(k.id, static_cast<KernelIdx>(i)).second) {
        return std::unexpected(PlanError{
            "duplicate kernel id '" + k.id + "'",
            "kernel." + k.id,
            ErrorRule::DuplicateId,
            "give every kernel a unique id",
        });
      }
      if (k.tg_x == 0u || k.tg_y == 0u || k.tg_z == 0u) {
        return std::unexpected(PlanError{
            "threadgroup dimension must be positive on all axes",
            "kernel." + k.id,
            ErrorRule::ZeroBlockDim,
            "set tg_x, tg_y, tg_z >= 1",
        });
      }

      auto checkGridAxis = [&](const GridAxisRule& axis,
                               const char* axis_label) -> std::optional<PlanError> {
        if (const auto* cd =
                std::get_if<GridAxisRule::CeilDivExtent>(&axis.data)) {
          if (cd->extent_idx >= plan.extent_names.size()) {
            return PlanError{
                "grid rule references unknown extent index",
                "kernel." + k.id + "." + axis_label,
                ErrorRule::UnknownReference,
                "declare the referenced extent in plan.extent_names",
            };
          }
          if (cd->divisor == 0u) {
            return PlanError{
                "grid axis divisor is zero",
                "kernel." + k.id + "." + axis_label,
                ErrorRule::InvalidDivisor,
                "use a positive integer divisor >= 1",
            };
          }
        }
        return std::nullopt;
      };
      if (auto e = checkGridAxis(k.grid_x, "grid_x")) return std::unexpected(*e);
      if (auto e = checkGridAxis(k.grid_y, "grid_y")) return std::unexpected(*e);
      if (auto e = checkGridAxis(k.grid_z, "grid_z")) return std::unexpected(*e);

      std::vector<uint32_t> used_slots;
      used_slots.reserve(k.bindings.size());
      std::ostringstream v_sig;
      std::ostringstream s_sig;
      bool first_v = true;
      bool first_s = true;

      for (const KernelBinding& b : k.bindings) {
        if (std::find(used_slots.begin(), used_slots.end(), b.slot) !=
            used_slots.end()) {
          return std::unexpected(PlanError{
              "duplicate argument buffer slot " + std::to_string(b.slot),
              "kernel." + k.id,
              ErrorRule::BindingConflict,
              "assign each binding a distinct Metal buffer(slot) index",
          });
        }
        used_slots.push_back(b.slot);

        if (const auto* ba = std::get_if<BufferArg>(&b.payload)) {
          if (ba->view_idx >= n_views) {
            return std::unexpected(PlanError{
                "buffer binding references unknown view index",
                "kernel." + k.id + ".slot[" + std::to_string(b.slot) + "]",
                ErrorRule::UnknownReference,
                "bind declared view ids",
            });
          }
          const AllocIdx alloc_idx = plan.views[ba->view_idx].alloc_idx;
          const AllocIdx root_idx = vp.resolved_allocs_[alloc_idx].root_alloc_idx;
          if ((!isWritableRole(plan.allocations[root_idx].role) ||
               !isWritableRole(plan.allocations[alloc_idx].role)) &&
              ba->access != BindingAccess::ReadOnly) {
            return std::unexpected(PlanError{
                "kernel attempts mutable access to immutable storage '" +
                    plan.allocations[root_idx].id + "'",
                "kernel." + k.id + ".slot[" + std::to_string(b.slot) + "]",
                ErrorRule::ReadOnlyWriteViolation,
                "bind immutable views with access 'r'",
            });
          }
          if (!first_v) v_sig << ';';
          first_v = false;
          v_sig << b.slot << ':' << bindingAccessName(ba->access) << ':'
                << vp.view_layout_sigs_[ba->view_idx];
        } else if (const auto* sc = std::get_if<ScalarConstArg>(&b.payload)) {
          // Only compile-time constant scalars enter the pipeline cache key.
          if (!first_s) s_sig << ';';
          first_s = false;
          s_sig << b.slot << ':' << formatScalarValueForSig(sc->value);
        } else if (const auto* se = std::get_if<ScalarExtentArg>(&b.payload)) {
          if (se->extent_idx >= plan.extent_names.size()) {
            return std::unexpected(PlanError{
                "scalar extent binding references unknown extent index",
                "kernel." + k.id + ".slot[" + std::to_string(b.slot) + "]",
                ErrorRule::UnknownReference,
                "declare the referenced extent in plan.extent_names",
            });
          }
          if (se->kind == ScalarKind::F32) {
            return std::unexpected(PlanError{
                "integer extent binding cannot use scalar width f32",
                "kernel." + k.id + ".slot[" + std::to_string(b.slot) + "]",
                ErrorRule::InvalidLayout,
                "use u32, u64, or i64 for extent scalar args",
            });
          }
          // Record ONLY the static ABI slot width (never the runtime value!).
          if (!first_s) s_sig << ';';
          first_s = false;
          s_sig << b.slot << ":dyn_" << scalarKindInfo(se->kind).name;
        }
      }

      vp.kernel_view_layout_sigs_[i] = v_sig.str();
      vp.kernel_scalar_spec_sigs_[i] = s_sig.str();

      for (KernelIdx dep : k.depends_on) {
        if (dep >= n_kernels) {
          return std::unexpected(PlanError{
              "kernel depends_on references unknown kernel index",
              "kernel." + k.id,
              ErrorRule::UnknownReference,
              "reference declared kernel ids in depends_on",
          });
        }
        if (dep == static_cast<KernelIdx>(i)) {
          return std::unexpected(PlanError{
              "kernel cannot depend on itself",
              "kernel." + k.id,
              ErrorRule::DagCycle,
              "remove self-edge from depends_on",
          });
        }
      }
    }
  }

  // 5. Iterative Kahn topological sort & transitive reachability bitset.
  std::vector<uint32_t> indegree(n_kernels, 0u);
  std::vector<std::vector<KernelIdx>> succs(n_kernels);
  for (size_t i = 0; i < n_kernels; ++i) {
    // Deduplicate edges so indegree counts match succ lists.
    std::vector<KernelIdx> deps = plan.kernels[i].depends_on;
    std::sort(deps.begin(), deps.end());
    deps.erase(std::unique(deps.begin(), deps.end()), deps.end());
    for (KernelIdx d : deps) {
      succs[d].push_back(static_cast<KernelIdx>(i));
      ++indegree[i];
    }
  }

  std::vector<KernelIdx> ready;
  ready.reserve(n_kernels);
  for (size_t i = 0; i < n_kernels; ++i) {
    if (indegree[i] == 0u) ready.push_back(static_cast<KernelIdx>(i));
  }

  vp.topo_order_.reserve(n_kernels);
  size_t q_head = 0;
  while (q_head < ready.size()) {
    const KernelIdx u = ready[q_head++];
    vp.topo_order_.push_back(u);
    for (KernelIdx v : succs[u]) {
      assert(indegree[v] > 0u);
      if (--indegree[v] == 0u) ready.push_back(v);
    }
  }
  if (vp.topo_order_.size() != n_kernels) {
    return std::unexpected(PlanError{
        "kernel dependency graph contains a cycle",
        "plan." + plan.name,
        ErrorRule::DagCycle,
        "ensure kernel depends_on edges form a DAG",
    });
  }

  const size_t words_per_row = (n_kernels + 63u) / 64u;
  std::vector<uint64_t> reach_bits(n_kernels * words_per_row, 0u);
  // Propagate reachability backwards along topo_order: reaches[u][v] iff path u ->+ v.
  for (size_t ti = n_kernels; ti > 0u; --ti) {
    const KernelIdx u = vp.topo_order_[ti - 1u];
    for (KernelIdx v : succs[u]) {
      bitsetSet(reach_bits, words_per_row, u, v);
      for (size_t w = 0; w < words_per_row; ++w) {
        reach_bits[u * words_per_row + w] |= reach_bits[v * words_per_row + w];
      }
    }
  }

  // 6. Proof-carrying physical buffer allocation & DAG-disjoint scratch pooling.
  // Every conflicting access must be ordered by a declared edge path.
  // Two distinct bindings of one kernel have no such ordering.
  struct Access { KernelIdx kernel; uint64_t begin, end; bool writes; };
  std::vector<std::vector<Access>> accesses(n_allocs);
  std::vector<std::vector<KernelIdx>> root_users(n_allocs);
  for (size_t ki = 0; ki < n_kernels; ++ki) {
    for (const KernelBinding& b : plan.kernels[ki].bindings) {
      if (const auto* ba = std::get_if<BufferArg>(&b.payload)) {
        const auto& v = plan.views[ba->view_idx];
        const auto& ra = vp.resolved_allocs_[v.alloc_idx];
        auto& users = root_users[ra.root_alloc_idx];
        const auto kidx = static_cast<KernelIdx>(ki);
        if (users.empty() || users.back() != kidx) users.push_back(kidx);
        if (!v.rows || !v.cols) continue;
        const uint64_t start = ra.phys_byte_offset + v.byte_offset;
        const uint64_t end = start + ((v.rows - 1u) * v.row_stride_elems +
            (v.cols - 1u) * v.col_stride_elems + 1u) * dtypeInfo(v.dtype).elem_bytes;
        const bool writes = ba->access != BindingAccess::ReadOnly;
        auto& prior = accesses[ra.root_alloc_idx];
        for (const auto& a : prior) {
          if ((writes || a.writes) && start < a.end && a.begin < end &&
              !bitsetGet(reach_bits, words_per_row, kidx, a.kernel) &&
              !bitsetGet(reach_bits, words_per_row, a.kernel, kidx)) {
            return std::unexpected(PlanError{"unordered overlapping mutable bindings", v.id,
                ErrorRule::BindingConflict, "use disjoint views or ordered kernels"});
          }
        }
        prior.push_back({kidx, start, end, writes});
      }
    }
  }

  std::vector<PhysBufIdx> root_to_phys(
      n_allocs, std::numeric_limits<PhysBufIdx>::max());
  std::vector<PhysBufIdx> scratch_pools;

  for (size_t i = 0; i < n_allocs; ++i) {
    if (vp.resolved_allocs_[i].is_alias) continue;
    const AllocSpec& a = plan.allocations[i];
    const auto aidx = static_cast<AllocIdx>(i);

    if (a.role == BufferRole::ScratchWorkspace &&
        std::holds_alternative<ZeroInit>(a.backing) &&
        !root_users[i].empty()) {
      // Reuse an existing scratch pool ONLY when every user of this scratch
      // allocation is strictly DAG-ordered before or after every user of every
      // existing member of that pool.
      std::optional<PhysBufIdx> chosen_pool;
      for (PhysBufIdx pidx : scratch_pools) {
        bool disjoint_from_all = true;
        for (AllocIdx existing : vp.physical_buffers_[pidx].member_allocs) {
          const bool ab = allReach(root_users[i], root_users[existing],
                                   reach_bits, words_per_row);
          const bool ba = allReach(root_users[existing], root_users[i],
                                   reach_bits, words_per_row);
          if (!ab && !ba) {
            disjoint_from_all = false;
            break;
          }
        }
        if (disjoint_from_all) {
          chosen_pool = pidx;
          break;
        }
      }
      if (chosen_pool) {
        PhysicalBufferSpec& pool = vp.physical_buffers_[*chosen_pool];
        pool.byte_size = std::max(pool.byte_size, a.byte_size);
        pool.alignment = std::max(pool.alignment, a.alignment);
        pool.member_allocs.push_back(aidx);
        root_to_phys[i] = *chosen_pool;
        continue;
      }
    }

    const auto pidx = static_cast<PhysBufIdx>(vp.physical_buffers_.size());
    PhysicalBufferSpec pb;
    pb.phys_idx = pidx;
    pb.role = a.role;
    pb.byte_size = a.byte_size;
    pb.alignment = a.alignment;
    pb.backing = a.backing;
    pb.member_allocs.push_back(aidx);
    vp.physical_buffers_.push_back(std::move(pb));
    root_to_phys[i] = pidx;

    if (a.role == BufferRole::ScratchWorkspace &&
        std::holds_alternative<ZeroInit>(a.backing) &&
        !root_users[i].empty()) {
      scratch_pools.push_back(pidx);
    }
  }

  for (size_t i = 0; i < n_allocs; ++i) {
    const AllocIdx root = vp.resolved_allocs_[i].root_alloc_idx;
    assert(root_to_phys[root] != std::numeric_limits<PhysBufIdx>::max());
    vp.resolved_allocs_[i].phys_buf_idx = root_to_phys[root];
  }

  return vp;
}

PhysBufIdx ValidatedPlan::viewPhysicalBuffer(ViewIdx v) const {
  assert(v < plan_.views.size());
  const AllocIdx a = plan_.views[v].alloc_idx;
  return resolved_allocs_[a].phys_buf_idx;
}

uint64_t ValidatedPlan::viewPhysicalByteOffset(ViewIdx v) const {
  assert(v < plan_.views.size());
  const ViewSpec& view = plan_.views[v];
  return resolved_allocs_[view.alloc_idx].phys_byte_offset + view.byte_offset;
}

std::optional<AllocIdx> ValidatedPlan::findAlloc(std::string_view id) const {
  for (size_t i = 0; i < plan_.allocations.size(); ++i) {
    if (plan_.allocations[i].id == id) return static_cast<AllocIdx>(i);
  }
  return std::nullopt;
}

std::optional<ViewIdx> ValidatedPlan::findView(std::string_view id) const {
  for (size_t i = 0; i < plan_.views.size(); ++i) {
    if (plan_.views[i].id == id) return static_cast<ViewIdx>(i);
  }
  return std::nullopt;
}

std::optional<KernelIdx> ValidatedPlan::findKernel(std::string_view id) const {
  for (size_t i = 0; i < plan_.kernels.size(); ++i) {
    if (plan_.kernels[i].id == id) return static_cast<KernelIdx>(i);
  }
  return std::nullopt;
}

std::optional<ExtentIdx> ValidatedPlan::findExtent(std::string_view name) const {
  for (size_t i = 0; i < plan_.extent_names.size(); ++i) {
    if (plan_.extent_names[i] == name) return static_cast<ExtentIdx>(i);
  }
  return std::nullopt;
}

std::expected<ResolvedPlanDispatch, PlanError> resolvePlanDispatches(
    const ValidatedPlan& plan, const ExtentValues& extents) {
  ResolvedPlanDispatch out;
  const auto& topo = plan.topoOrder();
  out.per_topo_kernel.reserve(topo.size());

  for (KernelIdx kidx : topo) {
    const KernelSpec& k = plan.kernels()[kidx];

    // Validate all three grid axes AND all scalar extent bindings before
    // deciding EmptyDispatch so an invalid extent on another axis or reduction
    // slot is never masked by a zero output axis.
    const auto gx = evalAxis(k.grid_x, k.tg_x, plan, extents, k.id, "grid_x");
    if (!gx) return std::unexpected(gx.error());
    const auto gy = evalAxis(k.grid_y, k.tg_y, plan, extents, k.id, "grid_y");
    if (!gy) return std::unexpected(gy.error());
    const auto gz = evalAxis(k.grid_z, k.tg_z, plan, extents, k.id, "grid_z");
    if (!gz) return std::unexpected(gz.error());

    std::vector<ResolvedScalarArg> scalars;
    for (const KernelBinding& b : k.bindings) {
      if (const auto* sc = std::get_if<ScalarConstArg>(&b.payload)) {
        scalars.push_back(ResolvedScalarArg{b.slot, sc->value});
      } else if (const auto* se = std::get_if<ScalarExtentArg>(&b.payload)) {
        const auto sv = evalScalarExtent(*se, plan, extents, k.id, b.slot);
        if (!sv) return std::unexpected(sv.error());
        scalars.push_back(ResolvedScalarArg{b.slot, *sv});
      }
    }

    if (*gx == 0u || *gy == 0u || *gz == 0u) {
      for (const auto& b : k.bindings) {
        const auto* arg = std::get_if<BufferArg>(&b.payload);
        if (!arg || arg->access == BindingAccess::ReadOnly) continue;
        const auto& v = plan.views()[arg->view_idx];
        if (plan.allocations()[v.alloc_idx].byte_size)
          return std::unexpected(PlanError{"empty dispatch would expose stale bytes", k.id,
              ErrorRule::InvalidLayout, "use an empty output allocation or a nonempty dispatch"});
      }
      out.per_topo_kernel.emplace_back(EmptyDispatch{});
    } else {
      out.per_topo_kernel.emplace_back(LaunchDispatch{
          .grid_x = *gx,
          .grid_y = *gy,
          .grid_z = *gz,
          .tg_x = k.tg_x,
          .tg_y = k.tg_y,
          .tg_z = k.tg_z,
          .scalars = std::move(scalars),
      });
    }
  }
  return out;
}

std::expected<ValidatedPlan, PlanError> parseExecutionPlan(
    std::string_view text, const std::filesystem::path& base_dir) {
  ExecutionPlan plan;
  plan.name = "unnamed_plan";

  std::unordered_map<std::string, ExtentIdx> extent_map;
  std::unordered_map<std::string, AllocIdx> alloc_map;
  std::unordered_map<std::string, ViewIdx> view_map;
  std::unordered_map<std::string, KernelIdx> kernel_map;

  struct PendingAlias {
    AllocIdx alloc_idx = 0;
    std::string parent_id;
    uint64_t offset = 0;
    size_t line_no = 0;
  };
  struct PendingDeps {
    KernelIdx kernel_idx = 0;
    std::vector<std::string> dep_ids;
    size_t line_no = 0;
  };
  std::vector<PendingAlias> pending_aliases;
  std::vector<PendingDeps> pending_deps;

  auto parseAxisToken = [&](std::string_view tok, size_t line_no)
      -> std::expected<GridAxisRule, PlanError> {
    tok = trimView(tok);
    const std::string where = "plan:line:" + std::to_string(line_no);
    if (tok == "unresolved") return GridAxisRule::makeUnresolved();
    constexpr std::string_view kConstPfx = "const:";
    if (tok.starts_with(kConstPfx)) {
      uint64_t val = 0;
      if (!parseU64Strict(tok.substr(kConstPfx.size()), val)) {
        return std::unexpected(PlanError{
            "invalid const grid axis '" + std::string(tok) + "'",
            where,
            ErrorRule::ParseSyntax,
            "use const:<unsigned_int>",
        });
      }
      return GridAxisRule::makeConst(val);
    }
    constexpr std::string_view kExtPfx = "extent:";
    constexpr std::string_view kDivSep = ":div:";
    if (tok.starts_with(kExtPfx)) {
      const std::string_view rest = tok.substr(kExtPfx.size());
      const size_t sep = rest.find(kDivSep);
      if (sep == std::string_view::npos) {
        return std::unexpected(PlanError{
            "malformed extent grid rule '" + std::string(tok) + "'",
            where,
            ErrorRule::ParseSyntax,
            "use extent:<name>:div:<divisor>",
        });
      }
      const std::string ext_name(rest.substr(0, sep));
      uint64_t div = 0;
      if (!parseU64Strict(rest.substr(sep + kDivSep.size()), div) ||
          div == 0u) {
        return std::unexpected(PlanError{
            "invalid divisor in grid rule '" + std::string(tok) + "'",
            where,
            ErrorRule::InvalidDivisor,
            "provide a positive integer divisor >= 1",
        });
      }
      const auto it = extent_map.find(ext_name);
      if (it == extent_map.end()) {
        return std::unexpected(PlanError{
            "unknown extent '" + ext_name + "' in grid rule",
            where,
            ErrorRule::UnknownReference,
            "declare 'extent\\t" + ext_name + "' before referencing it",
        });
      }
      return GridAxisRule::makeCeilDiv(it->second, div);
    }
    return std::unexpected(PlanError{
        "unrecognized grid axis rule '" + std::string(tok) + "'",
        where,
        ErrorRule::ParseSyntax,
        "use const:<N>, extent:<name>:div:<D>, or unresolved",
    });
  };

  size_t line_start = 0;
  size_t line_no = 0;
  while (line_start <= text.size()) {
    ++line_no;
    size_t line_end = text.find('\n', line_start);
    const bool at_eof = (line_end == std::string_view::npos);
    if (at_eof) line_end = text.size();
    const std::string_view raw_line =
        trimView(text.substr(line_start, line_end - line_start));
    line_start = at_eof ? text.size() + 1u : line_end + 1u;

    if (raw_line.empty() || raw_line.front() == '#') continue;

    const std::string where = "plan:line:" + std::to_string(line_no);
    const auto cols = splitChar(raw_line, '\t');
    const std::string_view tag = cols[0];

    if (tag == "plan") {
      if (cols.size() != 2u || trimView(cols[1]).empty()) {
        return std::unexpected(PlanError{
            "plan directive requires 1 name field",
            where,
            ErrorRule::ParseSyntax,
            "format: plan\\t<plan_name>",
        });
      }
      plan.name = std::string(trimView(cols[1]));
    } else if (tag == "profile") {
      if (plan.profile || cols.size() != 2u || !(plan.profile = metalProfile(cols[1]))) {
        return std::unexpected(PlanError{"invalid or duplicate Metal profile", where,
            ErrorRule::DeviceUnsupported, "select exactly one metal-m2-max or metal-m5-ultra"});
      }
    } else if (tag == "extent") {
      if (cols.size() != 2u || trimView(cols[1]).empty()) {
        return std::unexpected(PlanError{
            "extent directive requires 1 name field",
            where,
            ErrorRule::ParseSyntax,
            "format: extent\\t<extent_name>",
        });
      }
      const std::string name(trimView(cols[1]));
      const auto idx = static_cast<ExtentIdx>(plan.extent_names.size());
      if (!extent_map.emplace(name, idx).second) {
        return std::unexpected(PlanError{
            "duplicate extent '" + name + "'",
            where,
            ErrorRule::DuplicateId,
            "declare each extent once",
        });
      }
      plan.extent_names.push_back(name);
    } else if (tag == "alloc") {
      if (cols.size() != 6u) {
        return std::unexpected(PlanError{
            "alloc directive expects 6 tab-separated fields",
            where,
            ErrorRule::ParseSyntax,
            "format: alloc\\t<id>\\t<role>\\t<bytes>\\t<align>\\t<backing>",
        });
      }
      AllocSpec a;
      a.id = std::string(trimView(cols[1]));
      const auto role = parseBufferRole(trimView(cols[2]));
      if (!role) {
        return std::unexpected(PlanError{
            "unknown buffer role '" + std::string(cols[2]) + "'",
            where,
            ErrorRule::ParseSyntax,
            "use readonly_weight, mutable_state, caller_input, caller_output, or scratch_workspace",
        });
      }
      a.role = *role;
      if (!parseU64Strict(trimView(cols[3]), a.byte_size) ||
          !parseU64Strict(trimView(cols[4]), a.alignment)) {
        return std::unexpected(PlanError{
            "invalid byte_size or alignment in alloc directive",
            where,
            ErrorRule::ParseSyntax,
            "use unsigned integers for byte_size and alignment",
        });
      }

      const std::string_view back = trimView(cols[5]);
      const auto aidx = static_cast<AllocIdx>(plan.allocations.size());
      if (back == "zero") {
        a.backing = ZeroInit{};
      } else if (back == "caller") {
        a.backing = CallerSupplied{};
      } else if (back.starts_with("alias:")) {
        const std::string_view rest = back.substr(6u);
        const size_t plus = rest.rfind('+');
        if (plus == std::string_view::npos) {
          return std::unexpected(PlanError{
              "malformed alias backing '" + std::string(back) + "'",
              where,
              ErrorRule::ParseSyntax,
              "format: alias:<parent_alloc_id>+<byte_offset>",
          });
        }
        uint64_t off = 0;
        if (!parseU64Strict(rest.substr(plus + 1u), off)) {
          return std::unexpected(PlanError{
              "invalid byte offset in alias backing",
              where,
              ErrorRule::ParseSyntax,
              "use an unsigned integer byte offset",
          });
        }
        pending_aliases.push_back(PendingAlias{
            aidx, std::string(rest.substr(0, plus)), off, line_no});
        a.backing = AliasOf{0u, off};
      } else if (back.starts_with("safetensors:")) {
        const std::string_view rest = back.substr(12u);
        const size_t hash_pos = rest.find('#');
        const size_t at_pos = rest.rfind('@');
        if (hash_pos != std::string_view::npos) {
          const std::filesystem::path shard =
              resolvePath(base_dir, rest.substr(0, hash_pos));
          const std::string_view after_hash = rest.substr(hash_pos + 1u);
          const size_t sub_at = after_hash.find('@');
          const std::string tensor_name(
              sub_at == std::string_view::npos ? after_hash
                                               : after_hash.substr(0, sub_at));
          const auto info = inspectSafetensorsTensor(shard, tensor_name);
          if (!info) return std::unexpected(info.error());
          uint64_t slice_off = info->file_offset;
          uint64_t slice_len = info->byte_length;
          if (sub_at != std::string_view::npos) {
            const std::string_view sub = after_hash.substr(sub_at + 1u);
            const size_t plus = sub.find('+');
            uint64_t sub_off = 0;
            uint64_t sub_len = 0;
            if (plus == std::string_view::npos ||
                !parseU64Strict(sub.substr(0, plus), sub_off) ||
                !parseU64Strict(sub.substr(plus + 1u), sub_len)) {
              return std::unexpected(PlanError{
                  "malformed safetensors sub-slice '" + std::string(back) + "'",
                  where,
                  ErrorRule::ParseSyntax,
                  "format: safetensors:<path>#<tensor>@<sub_off>+<bytes>",
              });
            }
            uint64_t sub_end = 0;
            if (!checkedAddU64(sub_off, sub_len, sub_end) ||
                sub_end > info->byte_length) {
              return std::unexpected(PlanError{
                  "safetensors sub-slice exceeds tensor byte_length",
                  where,
                  ErrorRule::InvalidLayout,
                  "keep sub_off + bytes <= tensor byte_length",
              });
            }
            slice_off += sub_off;
            slice_len = sub_len;
          }
          if (a.byte_size == 0u) a.byte_size = slice_len;
          a.backing = SafetensorsSlice{shard.string(), slice_off, slice_len,
                                       tensor_name};
        } else if (at_pos != std::string_view::npos) {
          const std::filesystem::path shard =
              resolvePath(base_dir, rest.substr(0, at_pos));
          const std::string_view span = rest.substr(at_pos + 1u);
          const size_t plus = span.find('+');
          uint64_t off = 0;
          uint64_t len = 0;
          if (plus == std::string_view::npos ||
              !parseU64Strict(span.substr(0, plus), off) ||
              !parseU64Strict(span.substr(plus + 1u), len)) {
            return std::unexpected(PlanError{
                "malformed safetensors byte slice '" + std::string(back) + "'",
                where,
                ErrorRule::ParseSyntax,
                "format: safetensors:<path>@<offset>+<bytes>",
            });
          }
          if (a.byte_size == 0u) a.byte_size = len;
          a.backing = SafetensorsSlice{shard.string(), off, len, ""};
        } else {
          return std::unexpected(PlanError{
              "safetensors backing requires @<off>+<len> or #<tensor>",
              where,
              ErrorRule::ParseSyntax,
              "format: safetensors:<path>@<off>+<len> or safetensors:<path>#<tensor>",
          });
        }
      } else {
        return std::unexpected(PlanError{
            "unknown allocation backing '" + std::string(back) + "'",
            where,
            ErrorRule::ParseSyntax,
            "use zero, caller, safetensors:..., or alias:...",
        });
      }

      if (!alloc_map.emplace(a.id, aidx).second) {
        return std::unexpected(PlanError{
            "duplicate allocation id '" + a.id + "'",
            where,
            ErrorRule::DuplicateId,
            "give every allocation a unique id",
        });
      }
      plan.allocations.push_back(std::move(a));
    } else if (tag == "view") {
      if (cols.size() != 10u) {
        return std::unexpected(PlanError{
            "view directive expects 10 tab-separated fields",
            where,
            ErrorRule::ParseSyntax,
            "format: view\\t<id>\\t<alloc_id>\\t<dtype>\\t<rows>\\t<cols>\\t<rstride>\\t<cstride>\\t<byte_off>\\t<transposed>",
        });
      }
      ViewSpec v;
      v.id = std::string(trimView(cols[1]));
      const auto ait = alloc_map.find(std::string(trimView(cols[2])));
      if (ait == alloc_map.end()) {
        return std::unexpected(PlanError{
            "view references unknown alloc '" + std::string(cols[2]) + "'",
            where,
            ErrorRule::UnknownReference,
            "declare the allocation before referencing it in a view",
        });
      }
      v.alloc_idx = ait->second;
      const auto dt = parseDType(trimView(cols[3]));
      if (!dt) {
        return std::unexpected(PlanError{
            "unknown dtype '" + std::string(cols[3]) + "'",
            where,
            ErrorRule::ParseSyntax,
            "use f32, f16, bf16, f64, i64, i32, or u8",
        });
      }
      v.dtype = *dt;
      uint64_t trans = 0;
      if (!parseU64Strict(trimView(cols[4]), v.rows) ||
          !parseU64Strict(trimView(cols[5]), v.cols) ||
          !parseU64Strict(trimView(cols[6]), v.row_stride_elems) ||
          !parseU64Strict(trimView(cols[7]), v.col_stride_elems) ||
          !parseU64Strict(trimView(cols[8]), v.byte_offset) ||
          !parseU64Strict(trimView(cols[9]), trans) || trans > 1u) {
        return std::unexpected(PlanError{
            "invalid numeric field in view directive",
            where,
            ErrorRule::ParseSyntax,
            "provide unsigned integers for shape/strides/offset and 0|1 for transposed",
        });
      }
      v.transposed = (trans == 1u);
      const auto vidx = static_cast<ViewIdx>(plan.views.size());
      if (!view_map.emplace(v.id, vidx).second) {
        return std::unexpected(PlanError{
            "duplicate view id '" + v.id + "'",
            where,
            ErrorRule::DuplicateId,
            "give every view a unique id",
        });
      }
      plan.views.push_back(std::move(v));
    } else if (tag == "kernel") {
      if (cols.size() != 12u) {
        return std::unexpected(PlanError{
            "kernel directive expects 12 tab-separated fields",
            where,
            ErrorRule::ParseSyntax,
            "format: kernel\\t<id>\\t<msl>\\t<entry>\\t<arith>\\t<sched>\\t<shape_class>\\t<gx;gy;gz>\\t<tx>x<ty>x<tz>\\t<tg_mem>\\t<deps>\\t<bindings>",
        });
      }
      KernelSpec k;
      k.id = std::string(trimView(cols[1]));
      k.msl_source_path = resolvePath(base_dir, trimView(cols[2])).string();
      k.entry_name = std::string(trimView(cols[3]));
      const auto ac = parseArithContract(trimView(cols[4]));
      if (!ac) {
        return std::unexpected(PlanError{
            "unknown arith_contract '" + std::string(cols[4]) + "'",
            where,
            ErrorRule::ParseSyntax,
            "use strict_order, contract_only, reassoc_only, or relaxed_mma",
        });
      }
      k.arith_contract = *ac;
      k.schedule_id = std::string(trimView(cols[5]));
      k.shape_class = std::string(trimView(cols[6]));

      const auto axes = splitChar(trimView(cols[7]), ';');
      if (axes.size() != 3u) {
        return std::unexpected(PlanError{
            "grid rules require 3 semicolon-separated axes",
            where,
            ErrorRule::ParseSyntax,
            "format: <grid_x>;<grid_y>;<grid_z>",
        });
      }
      const auto gx = parseAxisToken(axes[0], line_no);
      if (!gx) return std::unexpected(gx.error());
      const auto gy = parseAxisToken(axes[1], line_no);
      if (!gy) return std::unexpected(gy.error());
      const auto gz = parseAxisToken(axes[2], line_no);
      if (!gz) return std::unexpected(gz.error());
      k.grid_x = *gx;
      k.grid_y = *gy;
      k.grid_z = *gz;

      const auto tgs = splitChar(trimView(cols[8]), 'x');
      if (tgs.size() != 3u || !parseU32Strict(tgs[0], k.tg_x) ||
          !parseU32Strict(tgs[1], k.tg_y) || !parseU32Strict(tgs[2], k.tg_z)) {
        return std::unexpected(PlanError{
            "invalid threadgroup size '" + std::string(cols[8]) + "'",
            where,
            ErrorRule::ParseSyntax,
            "format: <tg_x>x<tg_y>x<tg_z>",
        });
      }
      if (!parseU64Strict(trimView(cols[9]), std::get<SessionLaunch>(k.launch_abi).dynamic_scratch)) {
        return std::unexpected(PlanError{
            "invalid threadgroup_mem_bytes",
            where,
            ErrorRule::ParseSyntax,
            "provide unsigned byte count",
        });
      }

      const auto kidx = static_cast<KernelIdx>(plan.kernels.size());
      const std::string_view deps_sv = trimView(cols[10]);
      if (!deps_sv.empty() && deps_sv != "-") {
        PendingDeps pd;
        pd.kernel_idx = kidx;
        pd.line_no = line_no;
        for (std::string_view dep : splitChar(deps_sv, ',')) {
          dep = trimView(dep);
          if (!dep.empty()) pd.dep_ids.emplace_back(dep);
        }
        pending_deps.push_back(std::move(pd));
      }

      const std::string_view binds_sv = trimView(cols[11]);
      if (!binds_sv.empty() && binds_sv != "-") {
        for (std::string_view item : splitChar(binds_sv, ',')) {
          item = trimView(item);
          if (item.empty()) continue;
          const auto parts = splitChar(item, ':');
          if (parts.size() < 3u) {
            return std::unexpected(PlanError{
                "malformed binding '" + std::string(item) + "'",
                where,
                ErrorRule::ParseSyntax,
                "use buf:<slot>:<view>:<r|w|rw>, ext:<slot>:<u32|u64|i64>:<extent>, or <u32|u64|i64|f32>:<slot>:<val>",
            });
          }
          uint32_t slot = 0;
          if (!parseU32Strict(parts[1], slot)) {
            return std::unexpected(PlanError{
                "invalid slot number in binding '" + std::string(item) + "'",
                where,
                ErrorRule::ParseSyntax,
                "use an unsigned integer Metal buffer slot",
            });
          }
          if (parts[0] == "buf") {
            if (parts.size() != 4u) {
              return std::unexpected(PlanError{
                  "buf binding expects 4 colon fields",
                  where,
                  ErrorRule::ParseSyntax,
                  "format: buf:<slot>:<view_id>:<r|w|rw>",
              });
            }
            const auto vit = view_map.find(std::string(parts[2]));
            if (vit == view_map.end()) {
              return std::unexpected(PlanError{
                  "binding references unknown view '" + std::string(parts[2]) + "'",
                  where,
                  ErrorRule::UnknownReference,
                  "declare the view before referencing it in kernel bindings",
              });
            }
            const auto acc = parseBindingAccess(parts[3]);
            if (!acc) {
              return std::unexpected(PlanError{
                  "unknown binding access '" + std::string(parts[3]) + "'",
                  where,
                  ErrorRule::ParseSyntax,
                  "use r, w, or rw",
              });
            }
            k.bindings.push_back(KernelBinding{slot, BufferArg{vit->second, *acc}});
          } else if (parts[0] == "ext") {
            if (parts.size() != 4u) {
              return std::unexpected(PlanError{
                  "ext binding expects 4 colon fields",
                  where,
                  ErrorRule::ParseSyntax,
                  "format: ext:<slot>:<u32|u64|i64>:<extent_name>",
              });
            }
            const auto sk = parseScalarKind(parts[2]);
            if (!sk || *sk == ScalarKind::F32) {
              return std::unexpected(PlanError{
                  "invalid integer scalar width '" + std::string(parts[2]) + "'",
                  where,
                  ErrorRule::ParseSyntax,
                  "use u32, u64, or i64",
              });
            }
            const auto eit = extent_map.find(std::string(parts[3]));
            if (eit == extent_map.end()) {
              return std::unexpected(PlanError{
                  "binding references unknown extent '" + std::string(parts[3]) + "'",
                  where,
                  ErrorRule::UnknownReference,
                  "declare the extent before referencing it",
              });
            }
            k.bindings.push_back(
                KernelBinding{slot, ScalarExtentArg{eit->second, *sk}});
          } else if (const auto sk = parseScalarKind(parts[0])) {
            if (parts.size() != 3u) {
              return std::unexpected(PlanError{
                  "scalar constant binding expects 3 colon fields",
                  where,
                  ErrorRule::ParseSyntax,
                  "format: <u32|u64|i64|f32>:<slot>:<value>",
              });
            }
            ScalarValue val = uint32_t{0};
            switch (*sk) {
              case ScalarKind::U32: {
                uint32_t v = 0;
                if (!parseU32Strict(parts[2], v)) {
                  return std::unexpected(PlanError{
                      "invalid u32 literal '" + std::string(parts[2]) + "'",
                      where, ErrorRule::ParseSyntax, "provide a valid uint32",
                  });
                }
                val = v;
                break;
              }
              case ScalarKind::U64: {
                uint64_t v = 0;
                if (!parseU64Strict(parts[2], v)) {
                  return std::unexpected(PlanError{
                      "invalid u64 literal '" + std::string(parts[2]) + "'",
                      where, ErrorRule::ParseSyntax, "provide a valid uint64",
                  });
                }
                val = v;
                break;
              }
              case ScalarKind::I64: {
                int64_t v = 0;
                if (!parseI64Strict(parts[2], v)) {
                  return std::unexpected(PlanError{
                      "invalid i64 literal '" + std::string(parts[2]) + "'",
                      where, ErrorRule::ParseSyntax, "provide a valid int64",
                  });
                }
                val = v;
                break;
              }
              case ScalarKind::F32: {
                float v = 0.0f;
                if (!parseF32Strict(parts[2], v)) {
                  return std::unexpected(PlanError{
                      "invalid f32 literal '" + std::string(parts[2]) + "'",
                      where, ErrorRule::ParseSyntax, "provide a finite float32",
                  });
                }
                val = v;
                break;
              }
            }
            k.bindings.push_back(KernelBinding{slot, ScalarConstArg{val}});
          } else {
            return std::unexpected(PlanError{
                "unknown binding kind '" + std::string(parts[0]) + "'",
                where,
                ErrorRule::ParseSyntax,
                "use buf, ext, u32, u64, i64, or f32",
            });
          }
        }
      }

      if (!kernel_map.emplace(k.id, kidx).second) {
        return std::unexpected(PlanError{
            "duplicate kernel id '" + k.id + "'",
            where,
            ErrorRule::DuplicateId,
            "give every kernel a unique id",
        });
      }
      plan.kernels.push_back(std::move(k));
    } else {
      return std::unexpected(PlanError{
          "unknown plan directive '" + std::string(tag) + "'",
          where,
          ErrorRule::ParseSyntax,
          "expected profile, plan, extent, alloc, view, or kernel",
      });
    }
  }

  // Resolve deferred AliasOf parent references & kernel DAG edges.
  for (const PendingAlias& pa : pending_aliases) {
    const auto it = alloc_map.find(pa.parent_id);
    if (it == alloc_map.end()) {
      return std::unexpected(PlanError{
          "alias references unknown parent allocation '" + pa.parent_id + "'",
          "plan:line:" + std::to_string(pa.line_no),
          ErrorRule::UnknownReference,
          "declare parent allocation '" + pa.parent_id + "'",
      });
    }
    plan.allocations[pa.alloc_idx].backing = AliasOf{it->second, pa.offset};
  }
  for (const PendingDeps& pd : pending_deps) {
    for (const std::string& dep_id : pd.dep_ids) {
      const auto it = kernel_map.find(dep_id);
      if (it == kernel_map.end()) {
        return std::unexpected(PlanError{
            "kernel depends_on references unknown kernel '" + dep_id + "'",
            "plan:line:" + std::to_string(pd.line_no),
            ErrorRule::UnknownReference,
            "declare kernel '" + dep_id + "' in the plan",
        });
      }
      plan.kernels[pd.kernel_idx].depends_on.push_back(it->second);
    }
  }

  return ValidatedPlan::finalize(std::move(plan));
}

std::expected<ValidatedPlan, PlanError> parseExecutionPlanFile(
    const std::filesystem::path& plan_path) {
  std::ifstream ifs(plan_path);
  if (!ifs) {
    return std::unexpected(PlanError{
        "cannot open execution plan file",
        plan_path.string(),
        ErrorRule::ParseSyntax,
        "verify plan file path exists and is readable",
    });
  }
  std::ostringstream ss;
  ss << ifs.rdbuf();
  return parseExecutionPlan(ss.str(), plan_path.parent_path());
}

}  // namespace idris::ml
