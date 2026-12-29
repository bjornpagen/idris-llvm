// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// ExecutionPlan parsing, validation, DAG analysis, scratch pooling, and safetensors parsing.
#include "Plan.h"

#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>

#include <algorithm>
#include <array>
#include <bit>
#include <cerrno>
#include <charconv>
#include <cstring>
#include <numeric>
#include <unordered_map>
#include <unordered_set>

extern "C" void idris_rt_chez_kt128_init(uint8_t*, size_t, int64_t);
extern "C" void idris_rt_chez_kt128_update(uint8_t*, size_t, const uint8_t*, size_t, int64_t, int64_t);
extern "C" void idris_rt_chez_kt128_finalize(uint8_t*, size_t, uint8_t*, size_t);

namespace idris::ml {

std::string formatError(const PlanError& err) {
  return "unsupported/error [why=" + std::string(errorRuleName(err.why)) +
         "] where=" + err.where + " what=" + err.what + " guidance=" + err.guidance;
}

struct PinnedShard {
  std::string path;
  int fd;
  struct stat identity{};
  explicit PinnedShard(std::string name) : path(std::move(name)),
      fd(::open(path.c_str(), O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC)) {
    if (fd >= 0 && ::fstat(fd, &identity) != 0) identity = {};
  }
  ~PinnedShard() { if (fd >= 0) ::close(fd); }
  PinnedShard(const PinnedShard&) = delete;
  PinnedShard& operator=(const PinnedShard&) = delete;
  bool sparse() const {
#ifdef SEEK_HOLE
    auto hole = ::lseek(fd, 0, SEEK_HOLE);
    return hole >= 0 && hole < identity.st_size;
#else
    return false;
#endif
  }
  bool current() const {
    struct stat now{};
    if (!S_ISREG(identity.st_mode) || ::lstat(path.c_str(), &now)) return false;
#ifdef __APPLE__
    const auto a = identity.st_ctimespec, b = now.st_ctimespec;
#else
    const auto a = identity.st_ctim, b = now.st_ctim;
#endif
    return now.st_dev == identity.st_dev && now.st_ino == identity.st_ino &&
           now.st_size == identity.st_size && a.tv_sec == b.tv_sec && a.tv_nsec == b.tv_nsec;
  }
  bool read(char* dst, size_t len, size_t offset = 0) const {
    for (size_t done = 0; done < len;) {
      auto got = ::pread(fd, dst + done, len - done, static_cast<off_t>(offset + done));
      if (got < 0 && errno == EINTR) continue;
      if (got <= 0) return false;
      done += static_cast<size_t>(got);
    }
    return current();
  }
};

namespace {

using Bytes = std::string_view;
using Digest = std::array<uint8_t, 32>;

auto bad(const std::string& what, std::string where = "GPUPlan", ErrorRule rule = ErrorRule::ParseSyntax) {
  return std::unexpected(PlanError{what, std::move(where), rule,
      "regenerate from the checked producer and supply its trusted digest"});
}

Digest digest(Bytes a, Bytes b = {}) {
  alignas(8) uint8_t state[512];
  Digest result;
  idris_rt_chez_kt128_init(state, sizeof state, 0);
  for (auto s : {a, b}) if (!s.empty())
    idris_rt_chez_kt128_update(state, sizeof state,
        reinterpret_cast<const uint8_t*>(s.data()), s.size(), 0, static_cast<int64_t>(s.size()));
  idris_rt_chez_kt128_finalize(state, sizeof state, result.data(), result.size());
  return result;
}

std::string hex(const Digest& d) {
  constexpr char kHex[] = "0123456789abcdef";
  std::string out;
  out.reserve(64);
  for (auto x : d) { out += kHex[x >> 4]; out += kHex[x & 15]; }
  return out;
}

bool utf8(Bytes s) {
  for (size_t pos = 0; pos < s.size();) {
    auto c = static_cast<uint8_t>(s[pos++]);
    if (!c) return false;
    if (c < 128) continue;
    if (c < 194 || c > 244 || pos == s.size()) return false;
    auto second = static_cast<uint8_t>(s[pos]);
    if ((c == 224 && second < 160) || (c == 237 && second >= 160) ||
        (c == 240 && second < 144) || (c == 244 && second >= 144)) return false;
    for (int n = c < 224 ? 1 : c < 240 ? 2 : 3; n; --n)
      if (pos == s.size() || (static_cast<uint8_t>(s[pos++]) & 192) != 128) return false;
  }
  return true;
}

struct Cursor {
  Bytes rest;
  bool ok = true;
  Bytes take(uint64_t n) {
    if (!ok || n > rest.size()) { ok = false; return {}; }
    auto r = rest.substr(0, n);
    rest.remove_prefix(n);
    return r;
  }
  template <class T>
  T readLE() {
    auto s = take(sizeof(T));
    T v{};
    if (ok) std::memcpy(&v, s.data(), sizeof(T));
    return v;
  }
  uint8_t byte() { return readLE<uint8_t>(); }
  uint32_t n() { return readLE<uint32_t>(); }
  uint64_t q() { return readLE<uint64_t>(); }
  uint64_t size() {
    const uint64_t x = q();
    if (x > INT64_MAX) ok = false;
    return ok ? x : 0;
  }
  uint32_t count(size_t min_bytes) {
    uint32_t c = n();
    if (c > rest.size() / min_bytes) ok = false;
    return ok ? c : 0;
  }
  std::string text() {
    auto s = take(n());
    if (s.empty() || !utf8(s)) ok = false;
    return std::string(s);
  }
  bool done() const { return ok && rest.empty(); }
};

struct Envelope {
  std::array<uint64_t, 5> sizes{};
  const Product* product = nullptr;
  uint64_t features = 0;
  Digest requests{}, build{};
};

bool validSchedule(std::string_view name, uint64_t features) {
  constexpr std::array<std::string_view, 9> kModes{{
      "tiled_mma", "group_per_row", "single_group", "warp_per_row",
      "global_reduce", "element_1d", "element_2d", "scalar", "strict"}};
  return std::ranges::find(kModes, name) != kModes.end() &&
         (name == "tiled_mma") == ((features & 0xbu) != 0u);
}

bool nonZeroBytes(Bytes s) { return s.find_first_not_of('\0') != Bytes::npos; }

std::expected<Envelope, PlanError> envelope(
    Cursor& h, uint64_t length, Bytes exp_req = {}, Bytes exp_bld = {}) {
  if (length < 176 || length > INT64_MAX || h.take(4) != "GPUP" || h.n() != 2 || h.q() != length)
    return bad("invalid GPUP magic, version, flags or total length");
  Envelope hdr{};
  uint64_t tail = length - 176;
  for (auto& sz : hdr.sizes) {
    sz = h.size();
    if (sz > tail) return bad("section exceeds GPUPlan length");
    tail -= sz;
  }
  if (tail) return bad("trailing bytes");
  const auto target = h.byte();
  hdr.product = productFor(static_cast<Profile>(h.byte()));
  if (!hdr.product || hdr.product->target != target || h.byte() != hdr.product->language ||
      h.byte() != 0 || h.n() != 19) return bad("wrong GPU profile, language or wire");
  hdr.features = h.q();
  if ((hdr.features & hdr.product->features) != hdr.features || h.q() != 1)
    return bad("unsupported GPU features or credits");
  const auto req = h.take(32), bld = h.take(32);
  if (!nonZeroBytes(req) || !nonZeroBytes(bld)) return bad("missing producer identity");
  std::memcpy(hdr.requests.data(), req.data(), 32);
  std::memcpy(hdr.build.data(), bld.data(), 32);
  if (!exp_req.empty() && hex(hdr.requests) != exp_req) return bad("untrusted requests digest pin");
  if (!exp_bld.empty() && hex(hdr.build) != exp_bld) return bad("untrusted build digest pin");
  return hdr;
}

bool named(std::unordered_set<std::string>& names, const std::string& name) {
  return !name.empty() && names.insert(name).second;
}
bool checkedAddU64(uint64_t a, uint64_t b, uint64_t& out) { return !__builtin_add_overflow(a, b, &out); }
bool checkedMulU64(uint64_t a, uint64_t b, uint64_t& out) { return !__builtin_mul_overflow(a, b, &out); }
bool isPow2(uint64_t v) { return v && !(v & (v - 1u)); }
bool parseU64Strict(std::string_view sv, uint64_t& out) {
  const auto [p, ec] = std::from_chars(sv.data(), sv.data() + sv.size(), out);
  return ec == std::errc{} && p == sv.data() + sv.size();
}
std::optional<DType> parseSafetensorsDType(std::string_view sv) {
  constexpr std::array<std::pair<std::string_view, DType>, 7> kTypes{{
      {"BF16", DType::BF16}, {"F16", DType::F16}, {"F32", DType::F32}, {"F64", DType::F64},
      {"I64", DType::I64}, {"I32", DType::I32}, {"U8", DType::U8}}};
  const auto it = std::ranges::find(kTypes, sv, &std::pair<std::string_view, DType>::first);
  return it == kTypes.end() ? std::nullopt : std::optional<DType>(it->second);
}

struct JsonCursor {
  std::string_view src;
  size_t pos = 0;
  void skipWs() {
    while (pos < src.size() && (src[pos] == ' ' || src[pos] == '\t' || src[pos] == '\n' || src[pos] == '\r')) ++pos;
  }
  bool consume(char ch) {
    skipWs();
    if (pos < src.size() && src[pos] == ch) { ++pos; return true; }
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
        constexpr std::string_view kEsc = "\"\\/bfnrt", kMap = "\"\\/\b\f\n\r\t";
        if (pos >= src.size()) return std::nullopt;
        const size_t i = kEsc.find(src[pos++]);
        if (i == std::string_view::npos) return std::nullopt;
        out.push_back(kMap[i]);
      } else {
        if (static_cast<uint8_t>(c) < 32) return std::nullopt;
        out.push_back(c);
      }
    }
    return std::nullopt;
  }
  std::optional<uint64_t> parseU64() {
    skipWs();
    const size_t start = pos;
    while (pos < src.size() && src[pos] >= '0' && src[pos] <= '9') ++pos;
    if (pos == start || (pos - start > 1 && src[start] == '0')) return std::nullopt;
    uint64_t v = 0;
    return parseU64Strict(src.substr(start, pos - start), v) ? std::optional<uint64_t>(v) : std::nullopt;
  }
};

struct TensorInfo { DType dtype = DType::BF16; uint64_t file_offset = 0, byte_length = 0; };
using Directory = std::unordered_map<std::string, TensorInfo>;

std::expected<Directory, PlanError> directory(Bytes image, uint64_t len, const std::string& path) {
  auto corrupt = [&] { return bad("invalid safetensors header or slice", path, ErrorRule::SafetensorsIo); };
  Cursor head{image};
  auto body = head.take(head.size());
  if (!head.ok || body.empty() || body.size() > 64u * 1024u * 1024u || !utf8(body)) return corrupt();
  const auto n = body.size();
  JsonCursor cur{body};
  Directory table;
  bool has_meta = false;
  std::vector<std::pair<uint64_t, uint64_t>> spans;
  if (!cur.consume('{')) return corrupt();
  do {
    auto key = cur.parseString();
    if (!key || key->empty() || !cur.consume(':') || !cur.consume('{')) return corrupt();
    if (*key == "__metadata__") {
      if (has_meta) return corrupt();
      has_meta = true;
      if (!cur.consume('}')) {
        do { if (!cur.parseString() || !cur.consume(':') || !cur.parseString()) return corrupt(); }
        while (cur.consume(','));
        if (!cur.consume('}')) return corrupt();
      }
      continue;
    }
    if (table.contains(*key)) return corrupt();
    std::optional<DType> dtype;
    std::optional<uint64_t> begin, end;
    uint64_t elements = 1, bytes = 0;
    bool shaped = false;
    do {
      const auto field = cur.parseString();
      if (!field || !cur.consume(':')) return corrupt();
      if (*field == "dtype" && !dtype) {
        auto val = cur.parseString();
        if (!val || !(dtype = parseSafetensorsDType(*val))) return corrupt();
      } else if (*field == "shape" && !shaped) {
        shaped = true;
        if (!cur.consume('[')) return corrupt();
        if (!cur.consume(']')) {
          do {
            auto d = cur.parseU64();
            if (!d || !checkedMulU64(elements, *d, elements)) return corrupt();
          } while (cur.consume(','));
          if (!cur.consume(']')) return corrupt();
        }
      } else if (*field == "data_offsets" && !begin) {
        if (!cur.consume('[') || !(begin = cur.parseU64()) || !cur.consume(',') ||
            !(end = cur.parseU64()) || !cur.consume(']')) return corrupt();
      } else return corrupt();
    } while (cur.consume(','));
    if (!cur.consume('}') || !dtype || !shaped || !begin || !end || *begin > *end ||
        *end > len - 8 - n || !checkedMulU64(elements, dtypeInfo(*dtype).elem_bytes, bytes) ||
        bytes != *end - *begin) return corrupt();
    spans.emplace_back(*begin, *end);
    table.emplace(std::move(*key), TensorInfo{*dtype, 8 + n + *begin, bytes});
  } while (cur.consume(','));
  if (!cur.consume('}')) return corrupt();
  cur.skipWs();
  std::ranges::sort(spans);
  uint64_t next = 0;
  for (auto [start, end] : spans) { if (start != next) return corrupt(); next = end; }
  if (cur.pos != body.size() || next != len - 8 - n) return corrupt();
  return table;
}

struct Param { uint8_t kind, type, access; uint64_t alignment; };
uint64_t groups(const GridAxisRule& g, uint64_t extent) {
  return g.extent ? extent / g.value + (extent % g.value != 0) : g.value;
}

using Interval = std::pair<uint64_t, uint64_t>;
void addCovered(std::vector<Interval>& ivs, uint64_t lo, uint64_t hi) {
  auto it = std::lower_bound(ivs.begin(), ivs.end(), lo,
      [](const Interval& p, uint64_t v) { return p.second < v; });
  uint64_t nlo = lo, nhi = hi;
  auto end = it;
  while (end != ivs.end() && end->first <= nhi) {
    nlo = std::min(nlo, end->first);
    nhi = std::max(nhi, end->second);
    ++end;
  }
  if (it == end) ivs.insert(it, {nlo, nhi});
  else { *it = {nlo, nhi}; ivs.erase(it + 1, end); }
}
bool isCovered(const std::vector<Interval>& ivs, uint64_t lo, uint64_t hi) {
  auto it = std::lower_bound(ivs.begin(), ivs.end(), lo,
      [](const Interval& p, uint64_t v) { return p.second < v; });
  return it != ivs.end() && it->first <= lo && it->second >= hi;
}

std::expected<void, PlanError> decodeAllocs(
    Cursor& a, const std::filesystem::path& dir, ExecutionPlan& plan,
    std::vector<ResolvedAlloc>& resolved, std::vector<std::unique_ptr<const char[]>>& weights) {
  struct Shard { uint64_t size; Bytes key; size_t image; Directory table; };
  std::unordered_map<std::string, Shard> shards;
  std::unordered_set<std::string> seen;
  const auto n_allocs = a.count(23);
  auto& allocs = plan.allocations;
  for (AllocIdx i = 0; i < n_allocs; ++i) {
    auto& x = allocs.emplace_back();
    x.id = a.text();
    const uint8_t role = a.byte();
    x.byte_size = a.size();
    x.alignment = a.size();
    const auto backing = a.byte();
    if (!a.ok || !named(seen, x.id) || !role || role > 5 || !isPow2(x.alignment))
      return bad("invalid storage, alignment or duplicate name", x.id);
    x.role = static_cast<BufferRole>(role - 1);
    ResolvedAlloc r{i, i, 0, 0, false};
    if (backing == 1) {
    } else if (backing == 2 || backing == 5) {
      uint64_t key = 0;
      if ((role != 1 && role != 3) ||
          (backing == 5 && (!parseU64Strict(x.id, key) || std::to_string(key) != x.id)))
        return bad("invalid caller backing", x.id);
      x.backing = CallerSupplied{backing == 5};
    } else if (backing == 6) {
      const auto rel = a.text();
      const std::filesystem::path relp(rel);
      if (rel.empty() || relp.is_absolute() ||
          std::ranges::any_of(relp, [](const auto& part) { return part == ".."; }))
        return bad("invalid safetensors path", x.id, ErrorRule::SafetensorsIo);
      const auto file = (dir / relp).string();
      const auto len = a.size();
      const auto key = a.take(32);
      const auto tensor = a.text();
      if (!a.ok || role != 1 || len < 8 || !nonZeroBytes(key))
        return bad("invalid safetensors binding", x.id);
      auto [it, fresh] = shards.try_emplace(file);
      auto& shard = it->second;
      if (fresh) {
        PinnedShard src(file);
        if (!src.current() || src.identity.st_size != static_cast<int64_t>(len) || src.sparse())
          return bad("safetensors file size mismatch", file, ErrorRule::SafetensorsIo);
        std::unique_ptr<char[]> data(new (std::nothrow) char[len]);
        if (!data || !src.read(data.get(), len))
          return bad("cannot capture safetensors", file, ErrorRule::SafetensorsIo);
        const Bytes image(data.get(), len);
        if (std::memcmp(digest(image).data(), key.data(), 32))
          return bad("safetensors digest mismatch", file, ErrorRule::SafetensorsIo);
        auto meta = directory(image, len, file);
        if (!meta) return std::unexpected(meta.error());
        shard = {len, key, weights.size(), std::move(*meta)};
        weights.push_back(std::move(data));
      } else if (len != shard.size || key != shard.key)
        return bad("conflicting safetensors identity", file, ErrorRule::SafetensorsIo);
      const auto item = shard.table.find(tensor);
      if (item == shard.table.end()) return bad("missing tensor", file, ErrorRule::UnknownReference);
      if (item->second.byte_length != x.byte_size) return bad("safetensors size mismatch", x.id);
      x.backing = SafetensorsSlice{file, item->second.file_offset, x.byte_size, item->second.dtype, shard.image};
    } else if (backing == 4) {
      const auto parent = a.n();
      const auto off = a.size();
      if (!a.ok || parent >= i || x.role != allocs[parent].role || role == 4 ||
          off > allocs[parent].byte_size || x.byte_size > allocs[parent].byte_size - off)
        return bad("invalid or oversized alias", x.id, ErrorRule::AliasOutOfBounds);
      r.root_alloc_idx = resolved[parent].root_alloc_idx;
      r.phys_byte_offset = resolved[parent].phys_byte_offset + off;
      if (r.phys_byte_offset % x.alignment) return bad("misaligned alias", x.id, ErrorRule::InvalidAlignment);
      r.is_alias = true;
      allocs[r.root_alloc_idx].alignment = std::max(allocs[r.root_alloc_idx].alignment, x.alignment);
      x.backing = AliasOf{parent, off};
    } else {
      return bad("unknown backing", x.id);
    }
    resolved.push_back(r);
  }
  return a.done() ? std::expected<void, PlanError>{} : bad("storage framing");
}

std::expected<void, PlanError> decodeViews(
    Cursor& v, bool metal, ExecutionPlan& plan, const std::vector<ResolvedAlloc>& resolved) {
  std::unordered_set<std::string> seen;
  const auto& allocs = plan.allocations;
  const auto n_views = v.count(56);
  for (ViewIdx i = 0; i < n_views; ++i) {
    auto& x = plan.views.emplace_back();
    x.id = v.text();
    x.alloc_idx = v.n();
    const auto type = v.byte(), trans = v.byte();
    x.access = v.byte();
    if (!named(seen, x.id) || x.alloc_idx >= allocs.size() || !type || type > 7 ||
        (metal && type == 4) || trans > 1 || !x.access || x.access > 3 || v.n() != 2)
      return bad("invalid view metadata", x.id, ErrorRule::InvalidLayout);
    x.dtype = static_cast<DType>(type - 1);
    x.transposed = trans != 0;
    x.byte_offset = v.size();
    x.rows = v.size();
    x.cols = v.size();
    const uint64_t rs = v.size(), cs = v.size(), unit = dtypeInfo(x.dtype).elem_bytes;
    const auto& storage = allocs[x.alloc_idx];
    const auto& root = allocs[resolved[x.alloc_idx].root_alloc_idx];
    if (auto* st = std::get_if<SafetensorsSlice>(&root.backing); st && x.dtype != st->dtype)
      return bad("safetensors dtype mismatch", x.id);
    if (!v.ok || rs % unit || cs % unit || x.byte_offset % unit || storage.byte_size % unit ||
        storage.alignment < unit || x.byte_offset > storage.byte_size)
      return bad("invalid view units or bounds", x.id, ErrorRule::InvalidLayout);
    x.row_stride_elems = rs / unit;
    x.col_stride_elems = cs / unit;
    if ((x.access & 2) && isReadOnlyRole(storage.role))
      return bad("write to read-only storage", x.id, ErrorRule::ReadOnlyWriteViolation);
    if (x.rows && x.cols) {
      uint64_t rows = 0, cols = 0, span = 0;
      if (!checkedMulU64(rs, x.rows - 1, rows) || !checkedMulU64(cs, x.cols - 1, cols) ||
          !checkedAddU64(rows, cols, span) || !checkedAddU64(span, unit, span) ||
          span > storage.byte_size - x.byte_offset)
        return bad("view outside storage", x.id, ErrorRule::InvalidLayout);
      if (x.access & 2) {
        const auto gcd = std::gcd(rs, cs);
        if ((x.rows > 1 && !rs) || (x.cols > 1 && !cs) || (gcd && x.rows > cs / gcd && x.cols > rs / gcd))
          return bad("non-injective write", x.id, ErrorRule::InvalidLayout);
      }
    }
  }
  return v.done() ? std::expected<void, PlanError>{} : bad("view framing");
}

// Safe math still permits contraction within one expression. No later
// directive may override the plan's no-contract preamble.
bool fixedMath(Bytes src) {
  if (src.contains("_Pragma") || src.contains("__pragma") || src.contains('\\') ||
      src.contains("##") || src.contains('\0') || src.contains("fast::")) return false;
  bool fixed = false;
  while (!src.empty()) {
    auto line = src.substr(0, src.find_first_of("\n\r"));
    src.remove_prefix(line.size() + (line.size() < src.size() ? 1u : 0u));
    auto first = line.find_first_not_of(" \t");
    if (first == Bytes::npos) continue;
    line.remove_prefix(first);
    if (line.starts_with("//")) continue;
    if (!fixed) {
      if (line.starts_with("#include <") && line.ends_with('>')) continue;
      if (line != "#pragma clang fp contract(off)") return false;
      fixed = true;
    } else if (line.contains("pragma") && line != "#pragma unroll" &&
               line != "#pragma clang loop unroll(full)") return false;
  }
  return fixed;
}

std::expected<void, PlanError> decodePrograms(
    Cursor& c, Profile profile, bool metal, uint64_t features,
    ExecutionPlan& plan, std::vector<std::vector<Param>>& params) {
  const auto n_programs = c.count(88);
  params.resize(n_programs);
  std::unordered_set<Bytes> defs;
  uint64_t required = 0;
  for (uint32_t i = 0; i < n_programs; ++i) {
    const Bytes before = c.rest;
    auto& prog = plan.programs.emplace_back();
    prog.entry = c.text();
    auto advertised = c.take(32), data = c.take(c.size());
    if (!c.ok || data.empty() || !utf8(data) || prog.entry.empty())
      return bad("invalid code or entry");
    auto key = digest(data);
    if (std::memcmp(advertised.data(), key.data(), 32))
      return bad("kernel code digest mismatch");
    if (metal) {
      if (profile == Profile::M2Max && (data.contains("metal_tensor") || data.contains("mpp::")))
        return bad("M2 cannot authorize cooperative tensors", prog.entry, ErrorRule::DeviceUnsupported);
      if (!fixedMath(data))
        return bad("invalid Metal source directive", prog.entry, ErrorRule::ShaderCompileFailed);
    }
    prog.source = std::string(data);
    prog.digest = hex(key);
    prog.numeric = c.byte();
    prog.features = c.q();
    required |= prog.features;
    prog.schedule = c.text();
    if (!validSchedule(prog.schedule, prog.features) || c.n() != 32)
      return bad("invalid schedule or SIMD width", prog.entry);
    prog.static_scratch = c.size();
    prog.dynamic_scratch = c.size();
    prog.registers = c.n();
    if (metal && prog.dynamic_scratch % 16u)
      return bad("misaligned threadgroup memory", prog.entry, ErrorRule::InvalidAlignment);
    if (!c.ok || prog.numeric > 31 || (prog.numeric > 3 && (prog.numeric & 3) != 3) ||
        (metal && prog.registers) || (!metal && (!prog.registers || prog.registers > 255)) ||
        ((prog.features & 0xbu) && (prog.numeric & 3) != 3))
      return bad("invalid numerical policy or resources", prog.entry);
    const auto count = c.count(11);
    if (metal && count > 31)
      return bad("too many Metal slots", prog.entry, ErrorRule::BindingConflict);
    for (uint32_t j = 0; j < count; ++j) {
      const Param p{c.byte(), c.byte(), c.byte(), c.size()};
      const bool buf = p.kind == 1;
      const bool scalar = p.type == 5 || p.type == 8 || p.type == 9 || (p.type == 1 && p.kind == 2);
      const auto unit = buf && p.type && p.type <= 7 ? dtypeInfo(static_cast<DType>(p.type - 1)).elem_bytes
                                                     : (p.type == 5 || p.type == 9 ? 8u : 4u);
      if (!c.ok || !isPow2(p.alignment) ||
          !(buf ? p.type && p.type <= 7 && p.access && p.access <= 3 && p.alignment >= unit
                : (p.kind == 2 || p.kind == 3) && scalar && !p.access && p.alignment == unit))
        return bad("invalid argument declaration", prog.entry, ErrorRule::BindingConflict);
      params[i].push_back(p);
    }
    if (!c.ok || !defs.insert(before.substr(0, before.size() - c.rest.size())).second)
      return bad("truncated or duplicate program", prog.entry);
  }
  return (c.done() && required == features) ? std::expected<void, PlanError>{}
      : bad("kernel framing or feature mismatch");
}

bool wholeView(const ViewSpec& x, const AllocSpec& a) {
  uint64_t count = 0, size = 0;
  return !x.byte_offset && x.dense() && checkedMulU64(x.rows, x.cols, count) &&
         checkedMulU64(count, dtypeInfo(x.dtype).elem_bytes, size) && size == a.byte_size;
}

std::expected<void, PlanError> checkAccessAndPool(
    ExecutionPlan& plan, std::vector<ResolvedAlloc>& resolved,
    std::vector<PhysicalBufferSpec>& pools, const std::vector<uint8_t>& access,
    const std::vector<bool>& checked) {
  const auto n_allocs = plan.allocations.size(), n_views = plan.views.size(), n_kernels = plan.kernels.size();
  auto& allocs = plan.allocations;
  std::vector<KernelIdx> stack, chain(n_kernels);
  for (KernelIdx i = 0; i < n_kernels; ++i) {
    const auto& deps = plan.kernels[i].depends_on;
    chain[i] = !deps.empty() && deps.back() + 1 == i ? chain[i - 1] : i;
  }
  std::vector<uint64_t> visited(n_kernels);
  uint64_t mark = 0;
  auto ordered = [&](KernelIdx u, KernelIdx z) {
    if (u >= z) return false;
    if (u >= chain[z]) return true;
    ++mark;
    stack.assign(1, z);
    while (!stack.empty()) {
      auto node = stack.back(); stack.pop_back();
      for (auto pred : plan.kernels[node].depends_on) {
        if (pred == u) return true;
        if (pred > u && visited[pred] != mark) { visited[pred] = mark; stack.push_back(pred); }
      }
    }
    return false;
  };
  struct Access { KernelIdx kernel; uint64_t begin, end; bool writes; };
  std::vector<std::vector<Access>> accesses(n_allocs);
  std::vector<std::vector<Interval>> written_dense(n_allocs);
  std::vector<std::vector<KernelIdx>> users(n_allocs);
  for (KernelIdx i = 0; i < n_kernels; ++i) {
    for (const auto& b : plan.kernels[i].bindings) {
      const auto* arg = std::get_if<BufferArg>(&b.payload);
      if (!arg) continue;
      const auto& x = plan.views[arg->view_idx];
      if (!x.rows || !x.cols) continue;
      const auto& ra = resolved[x.alloc_idx];
      const auto root = ra.root_alloc_idx;
      if (isReadOnlyRole(allocs[root].role)) continue;
      if (users[root].empty() || users[root].back() != i) users[root].push_back(i);
      const uint64_t begin = ra.phys_byte_offset + x.byte_offset;
      const uint64_t end = begin + ((x.rows - 1) * x.row_stride_elems +
          (x.cols - 1) * x.col_stride_elems + 1) * dtypeInfo(x.dtype).elem_bytes;
      const bool writes = arg->access != BindingAccess::ReadOnly;
      auto& prior = accesses[root];
      for (const auto& t : prior)
        if ((writes || t.writes) && begin < t.end && t.begin < end && !ordered(t.kernel, i))
          return bad("unordered overlapping mutable bindings", x.id, ErrorRule::BindingConflict);
      if (allocs[root].role == BufferRole::ScratchWorkspace) {
        if (arg->access != BindingAccess::WriteOnly && !isCovered(written_dense[root], begin, end))
          return bad("scratch read without covering write", x.id);
        if (writes && x.dense()) addCovered(written_dense[root], begin, end);
      }
      prior.push_back({i, begin, end, writes});
    }
  }
  for (ViewIdx i = 0; i < n_views && n_kernels; ++i) {
    const auto& x = plan.views[i];
    if (x.dtype == DType::I64 && x.access == 1 && !checked[x.alloc_idx])
      return bad("missing index validation", x.id);
    if (x.access != access[i])
      return bad("inconsistent view access", x.id, ErrorRule::BindingConflict);
  }
  auto before = [&](AllocIdx x, AllocIdx y) {
    if (users[x].empty() || users[y].empty() || users[x].back() >= users[y].front()) return false;
    for (auto u : users[x]) for (auto z : users[y]) if (!ordered(u, z)) return false;
    return true;
  };
  std::vector<PhysBufIdx> scratch_pools;
  for (AllocIdx i = 0; i < n_allocs; ++i) {
    auto& r = resolved[i];
    if (r.is_alias) { r.phys_buf_idx = resolved[r.root_alloc_idx].phys_buf_idx; continue; }
    const auto& x = allocs[i];
    std::optional<PhysBufIdx> best_idx;
    if (x.role == BufferRole::ScratchWorkspace) {
      bool best_fits = false;
      uint64_t best_diff = UINT64_MAX;
      for (PhysBufIdx pid : scratch_pools) {
        const auto& p = pools[pid];
        if (!std::ranges::all_of(p.member_allocs, [&](AllocIdx j) { return before(i, j) || before(j, i); })) continue;
        const bool fits = p.byte_size >= x.byte_size;
        const uint64_t diff = fits ? p.byte_size - x.byte_size : x.byte_size - p.byte_size;
        if (!best_idx || (fits && !best_fits) || (fits == best_fits && diff < best_diff)) {
          best_idx = pid; best_fits = fits; best_diff = diff;
        }
      }
    }
    if (!best_idx) {
      r.phys_buf_idx = static_cast<PhysBufIdx>(pools.size());
      if (x.role == BufferRole::ScratchWorkspace) scratch_pools.push_back(r.phys_buf_idx);
      pools.push_back({r.phys_buf_idx, x.role, x.byte_size, x.alignment, {i}});
    } else {
      auto& p = pools[*best_idx];
      r.phys_buf_idx = p.phys_idx;
      p.byte_size = std::max(p.byte_size, x.byte_size);
      p.alignment = std::max(p.alignment, x.alignment);
      p.member_allocs.push_back(i);
    }
  }
  return {};
}

}  // namespace

struct PlanDecoder {
  static std::expected<void, PlanError> decodeDispatches(
      Cursor& d, bool metal, const ValidatedPlan& vp, ExecutionPlan& plan,
      const std::vector<std::vector<Param>>& params, std::vector<uint8_t>& access) {
    const auto& allocs = plan.allocations;
    const auto n_allocs = allocs.size(), n_views = plan.views.size(), n_programs = plan.programs.size();
    std::unordered_set<std::string> seen;
    const auto n_extents = d.count(29);
    for (uint32_t i = 0; i < n_extents; ++i) {
      auto name = d.text();
      ExtentLaw law{d.size(), d.size(), d.size()};
      if (!d.ok || !named(seen, name) || law.maximum < law.minimum || !law.multiple)
        return bad("invalid or duplicate extent", name);
      plan.extent_names.push_back(std::move(name));
      plan.laws.push_back(law);
    }
    seen.clear();
    const auto n_kernels = d.count(54);
    std::vector<bool> used(n_programs, false), indexed_output(n_allocs, false);
    auto maxGroups = [&](const GridAxisRule& g) {
      return groups(g, g.extent ? plan.laws[*g.extent].maximum : 0);
    };
    for (KernelIdx i = 0; i < n_kernels; ++i) {
      auto& k = plan.kernels.emplace_back();
      k.id = d.text();
      k.program = d.n();
      const auto mode = d.byte();
      if (!d.ok || !named(seen, k.id) || k.program >= n_programs || !mode || mode > 2)
        return bad("invalid dispatch identity", k.id);
      used[k.program] = true;
      k.base = mode == 1 ? AddressBase::IndexedStorage : AddressBase::DenseView;
      if (mode == 1 && plan.programs[k.program].dynamic_scratch) return bad("indexed dynamic scratch", k.id);
      for (auto left = d.count(4); left; --left) {
        auto j = d.n();
        if (j >= i || (!k.depends_on.empty() && k.depends_on.back() >= j))
          return bad("dependencies must be sorted earlier dispatches", k.id, ErrorRule::DagCycle);
        k.depends_on.push_back(j);
      }
      for (auto* g : {&k.grid_x, &k.grid_y, &k.grid_z}) {
        const auto tag = d.byte();
        if (tag == 2) {
          g->extent = d.n();
          if (*g->extent >= n_extents) return bad("invalid grid extent", k.id);
        } else if (tag != 1) return bad("unknown grid rule", k.id);
        g->value = d.size();
        if (tag == 2 && !g->value) return bad("zero grid divisor", k.id, ErrorRule::InvalidDivisor);
      }
      k.tg_x = d.n(); k.tg_y = d.n(); k.tg_z = d.n();
      if (!k.tg_x || !k.tg_y || !k.tg_z) return bad("zero team", k.id, ErrorRule::ZeroBlockDim);
      if (metal && (uint64_t{k.tg_x} * k.tg_y > 1024u / k.tg_z ||
          plan.programs[k.program].dynamic_scratch > 32768u))
        return bad("Metal threadgroup or shared memory limit exceeded", k.id, ErrorRule::ThreadgroupExceeded);
      if (metal && (maxGroups(k.grid_x) > UINT32_MAX / k.tg_x || maxGroups(k.grid_y) > UINT32_MAX / k.tg_y ||
          maxGroups(k.grid_z) > UINT32_MAX / k.tg_z))
        return bad("Metal 32-bit grid overflow", k.id, ErrorRule::OverflowExtent);
      if (!metal && (k.tg_z > 64 || uint64_t{k.tg_x} * k.tg_y > 1024u / k.tg_z ||
          maxGroups(k.grid_x) > 2147483647u || maxGroups(k.grid_y) > 65535u || maxGroups(k.grid_z) > 65535u))
        return bad("PTX block or grid limit exceeded", k.id, ErrorRule::ThreadgroupExceeded);
      for (auto p : params[k.program]) {
        KernelBinding arg;
        arg.slot = static_cast<uint32_t>(k.bindings.size());
        if (p.kind == 1) {
          const auto ref = d.n();
          if (ref >= n_views) return bad("invalid view binding", k.id, ErrorRule::BindingConflict);
          const auto& view = plan.views[ref];
          if (mode == 2 && !view.dense())
            return bad("session requires contiguous row-major storage", view.id, ErrorRule::InvalidLayout);
          if ((p.access & 2) && !(view.access & 2))
            return bad("write on read-only view", view.id, ErrorRule::ReadOnlyWriteViolation);
          if (p.type - 1 != static_cast<int>(view.dtype) || (p.access & view.access) != p.access ||
              p.alignment > allocs[view.alloc_idx].alignment || vp.bindingOffset(k, ref) % p.alignment)
            return bad("view and parameter disagree", view.id, ErrorRule::BindingConflict);
          access[ref] |= p.access;
          arg.payload = BufferArg{ref, static_cast<BindingAccess>(p.access - 1)};
        } else if (p.kind == 2) {
          const auto bits = d.q();
          if (p.alignment == 4 && bits > UINT32_MAX) return bad("unused high scalar bits", k.id);
          const auto lo = static_cast<uint32_t>(bits);
          if (p.type == 1) arg.payload = ScalarConstArg{std::bit_cast<float>(lo)};
          if (p.type == 5) arg.payload = ScalarConstArg{std::bit_cast<int64_t>(bits)};
          if (p.type == 8) arg.payload = ScalarConstArg{lo};
          if (p.type == 9) arg.payload = ScalarConstArg{bits};
        } else {
          const auto idx = d.n();
          if (idx >= n_extents || (p.type == 8 && plan.laws[idx].maximum > UINT32_MAX))
            return bad("invalid extent binding", k.id);
          arg.payload = ScalarExtentArg{idx, p.type == 8 ? ScalarKind::U32 : p.type == 9 ? ScalarKind::U64 : ScalarKind::I64};
        }
        k.bindings.push_back(std::move(arg));
      }
      if (k.base == AddressBase::IndexedStorage) {
        std::optional<uint64_t> rows;
        if (n_extents) return bad("indexed launch cannot import extents", k.id, ErrorRule::BindingConflict);
        for (const auto& b : k.bindings) {
          if (const auto* arg = std::get_if<BufferArg>(&b.payload)) {
            const auto& x = plan.views[arg->view_idx];
            const auto& allocation = allocs[x.alloc_idx];
            if (arg->access == BindingAccess::ReadOnly && !rows &&
                (allocation.role == BufferRole::CallerInput || allocation.role == BufferRole::ReadOnlyWeight))
              continue;
            if (arg->access != BindingAccess::WriteOnly || allocation.role != BufferRole::CallerOutput ||
                indexed_output[x.alloc_idx] || (rows && *rows != x.rows) || !wholeView(x, allocation))
              return bad("indexed output binding", k.id, ErrorRule::BindingConflict);
            indexed_output[x.alloc_idx] = true;
            rows = x.rows;
          } else {
            const auto* cst = std::get_if<ScalarConstArg>(&b.payload);
            const auto* n = cst ? std::get_if<int64_t>(&cst->value) : nullptr;
            if (!n || &b != &k.bindings.back() || !rows || *n != static_cast<int64_t>(*rows))
              return bad("indexed row count mismatch", k.id, ErrorRule::BindingConflict);
          }
        }
        if (!rows) return bad("missing indexed result", k.id, ErrorRule::BindingConflict);
      }
      if (!d.ok || d.byte() != 1) return bad("invalid dispatch completion", k.id);
    }
    if (!d.done() || std::ranges::find(used, false) != used.end() || (!n_kernels && n_extents))
      return bad("dispatch framing or unused program");
    for (const auto& x : allocs) {
      if (n_kernels && x.byte_size && isReadOnlyRole(x.role) &&
          std::holds_alternative<ZeroInit>(x.backing)) return bad("missing backing for nonempty input", x.id);
      if (!n_kernels && !std::holds_alternative<ZeroInit>(x.backing)) return bad("empty plan must not request payloads", x.id);
    }
    return {};
  }

  static std::expected<void, PlanError> decodeExportsAndChecks(
      Cursor& e, ExecutionPlan& plan, const std::vector<uint8_t>& access, std::vector<bool>& checked) {
    const auto& allocs = plan.allocations;
    const auto n_allocs = allocs.size(), n_views = plan.views.size();
    std::vector<bool> exported(n_allocs, false);
    std::optional<ViewIdx> prev;
    for (auto count = e.count(5); count; --count) {
      const auto idx = e.n();
      if (idx >= n_views || e.byte() != 1 || (prev && idx <= *prev))
        return bad("duplicate, unordered or invalid export");
      prev = idx;
      const auto& x = plan.views[idx];
      const auto id = x.alloc_idx;
      if (allocs[id].role != BufferRole::CallerOutput || exported[id] || !(x.access & 2) ||
          !wholeView(x, allocs[id]) || (allocs[id].byte_size && !(access[idx] & 2)))
        return bad("invalid or unwritten output", x.id);
      exported[id] = true;
    }
    if (!prev) return bad("missing output export");
    for (AllocIdx i = 0; i < n_allocs; ++i)
      if (allocs[i].role == BufferRole::CallerOutput && !exported[i]) return bad("missing export", allocs[i].id);
    for (auto count = e.count(13); count; --count) {
      const auto tag = e.byte();
      const auto idx = e.n();
      const auto limit = e.size();
      if (!e.ok || idx >= n_views || !tag || tag > 2) return bad("invalid index obligation");
      const auto& x = plan.views[idx];
      const auto id = x.alloc_idx;
      if (x.dtype != DType::I64 || !wholeView(x, allocs[id]) || x.access != 1 || checked[id] ||
          !std::holds_alternative<CallerSupplied>(allocs[id].backing))
        return bad("invalid index slot", x.id);
      checked[id] = true;
      plan.checks.push_back({id, tag == 1, limit});
    }
    return e.done() ? std::expected<void, PlanError>{} : bad("export framing");
  }

  static std::expected<ValidatedPlan, PlanError> decodeWithEnvelope(
      const Envelope& hdr, Bytes bytes, Bytes expected, const std::filesystem::path& dir) {
    const auto& [sizes, product, features, req_d, bld_d] = hdr;
    const auto body = digest(bytes.substr(0, 144), bytes.substr(176));
    if (hex(body) != expected || std::memcmp(bytes.data() + 144, body.data(), 32))
      return bad("untrusted GPUPlan digest");
    Cursor h{bytes.substr(176)};
    Cursor a{h.take(sizes[0])}, v{h.take(sizes[1])}, c{h.take(sizes[2])},
           d{h.take(sizes[3])}, e{h.take(sizes[4])};
    if (!h.done()) return bad("invalid section lengths");

    ValidatedPlan vp;
    vp.requests_digest_ = hex(req_d);
    vp.build_digest_ = hex(bld_d);
    auto& plan = vp.plan_;
    plan.profile = product->profile;
    const bool metal = product->language == 1;
    plan.name = a.text();
    auto& allocs = plan.allocations;
    auto& resolved = vp.resolved_allocs_;
    std::vector<std::vector<Param>> params;
    std::vector<uint8_t> access;
    std::vector<bool> checked;
    auto r = decodeAllocs(a, dir, plan, resolved, vp.weights_)
        .and_then([&] { return decodeViews(v, metal, plan, resolved); })
        .and_then([&] { return decodePrograms(c, plan.profile, metal, features, plan, params); })
        .and_then([&] {
          access.assign(plan.views.size(), 0);
          checked.assign(allocs.size(), false);
          return decodeDispatches(d, metal, vp, plan, params, access);
        })
        .and_then([&] { return decodeExportsAndChecks(e, plan, access, checked); })
        .and_then([&] { return checkAccessAndPool(plan, resolved, vp.physical_buffers_, access, checked); });
    if (!r) return std::unexpected(r.error());
    // Precompute static single-dense-external binding eligibility ONCE at decode
    // so MetalSession::encodeChecked never re-validates static plan invariants.
    if (plan.kernels.size() == 1 && plan.kernels[0].base == AddressBase::DenseView &&
        vp.physical_buffers_.size() <= 31u) {
      vp.external_dense_ok_ = std::ranges::all_of(plan.kernels[0].bindings, [&](const auto& b) {
        const auto* arg = std::get_if<BufferArg>(&b.payload);
        if (!arg) return true;
        const auto& view = plan.views[arg->view_idx];
        const auto& ra = resolved[view.alloc_idx];
        const auto& root = allocs[ra.root_alloc_idx];
        const auto* caller = std::get_if<CallerSupplied>(&root.backing);
        const bool input = root.role == BufferRole::CallerInput && caller && !caller->typed_file &&
                           arg->access == BindingAccess::ReadOnly;
        const bool output = root.role == BufferRole::CallerOutput &&
                            std::holds_alternative<ZeroInit>(root.backing) &&
                            arg->access == BindingAccess::WriteOnly;
        return (input || output) && !view.byte_offset && (!ra.is_alias || ra.phys_byte_offset == 0) &&
               wholeView(view, allocs[view.alloc_idx]);
      });
    }
    vp.buildLookupTables();
    return vp;
  }
};

std::expected<ValidatedPlan, PlanError> ValidatedPlan::decode(
    Bytes bytes, Bytes expected, const std::filesystem::path& dir, Bytes exp_req, Bytes exp_bld) {
  if (bytes.size() < 176 || bytes.size() > INT64_MAX || expected.size() != 64)
    return bad("missing trusted digest or truncated GPUPlan");
  Cursor h{bytes};
  auto hdr = envelope(h, bytes.size(), exp_req, exp_bld);
  if (!hdr) return std::unexpected(hdr.error());
  return PlanDecoder::decodeWithEnvelope(*hdr, bytes, expected, dir);
}

std::expected<ValidatedPlan, PlanError> readPlan(
    const std::filesystem::path& path, Bytes expected, Bytes exp_req, Bytes exp_bld) {
  PinnedShard file(path.string());
  if (!file.current() || file.identity.st_size < 176 || expected.size() != 64)
    return bad("invalid GPUPlan file or trusted digest", path.string());
  std::array<char, 176> header{};
  if (!file.read(header.data(), header.size())) return bad("truncated GPUP header");
  Cursor h{Bytes(header.data(), header.size())};
  const auto length = static_cast<uint64_t>(file.identity.st_size);
  auto hdr = envelope(h, length, exp_req, exp_bld);
  if (!hdr) return std::unexpected(hdr.error());
  Digest advertised{};
  std::memcpy(advertised.data(), header.data() + 144, advertised.size());
  if (hex(advertised) != expected) return bad("untrusted GPUPlan digest");
  if (file.sparse()) return bad("sparse GPUPlan");
  std::unique_ptr<char[]> bytes(new (std::nothrow) char[length]);
  if (!bytes) return bad("plan buffer unavailable", path.string(), ErrorRule::AllocationFailed);
  std::memcpy(bytes.get(), header.data(), header.size());
  if (!file.read(bytes.get() + header.size(), length - header.size(), header.size()))
    return bad("changed GPUPlan file");
  return PlanDecoder::decodeWithEnvelope(*hdr, Bytes(bytes.get(), length), expected, path.parent_path());
}

bool ValidatedPlan::hasIndexLaw(AllocIdx idx) const {
  return std::ranges::any_of(plan_.checks, [idx](IndexLaw law) { return idx == law.alloc; });
}

bool ValidatedPlan::validPayload(AllocIdx idx, std::span<const uint8_t> bytes) const {
  if (idx >= plan_.allocations.size() || bytes.size() != plan_.allocations[idx].byte_size) return false;
  for (auto law : plan_.checks) if (idx == law.alloc) {
    uint64_t prev = 0;
    for (size_t i = 0; i < bytes.size(); i += 8) {
      uint64_t x = 0;
      std::memcpy(&x, bytes.data() + i, 8);
      if (law.csr ? ((!i && x) || x < prev || x > law.limit) : x >= law.limit) return false;
      prev = x;
    }
    if (law.csr && (bytes.empty() || prev != law.limit)) return false;
  }
  return true;
}

PhysBufIdx ValidatedPlan::viewPhysicalBuffer(ViewIdx idx) const {
  return resolved_allocs_[plan_.views[idx].alloc_idx].phys_buf_idx;
}

uint64_t ValidatedPlan::bindingOffset(const KernelSpec& k, ViewIdx idx) const {
  const auto& view = plan_.views[idx];
  return resolved_allocs_[view.alloc_idx].phys_byte_offset +
      (k.base == AddressBase::IndexedStorage ? 0 : view.byte_offset);
}

void ValidatedPlan::buildLookupTables() {
  alloc_index_.reserve(plan_.allocations.size());
  for (AllocIdx i = 0; i < plan_.allocations.size(); ++i) alloc_index_.emplace(plan_.allocations[i].id, i);
  extent_index_.reserve(plan_.extent_names.size());
  for (ExtentIdx i = 0; i < plan_.extent_names.size(); ++i) extent_index_.emplace(plan_.extent_names[i], i);
}

std::optional<AllocIdx> ValidatedPlan::findAlloc(std::string_view id) const {
  const auto it = alloc_index_.find(id);
  return it == alloc_index_.end() ? std::nullopt : std::optional<AllocIdx>(it->second);
}

std::optional<ExtentIdx> ValidatedPlan::findExtent(std::string_view name) const {
  const auto it = extent_index_.find(name);
  return it == extent_index_.end() ? std::nullopt : std::optional<ExtentIdx>(it->second);
}

std::expected<ResolvedPlanDispatch, PlanError> resolvePlanDispatches(
    const ValidatedPlan& plan, const ExtentValues& extents) {
  const auto& xs = extents.values;
  if (xs.size() != plan.laws().size()) return bad("extent count mismatch");
  for (size_t i = 0; i < xs.size(); ++i) {
    const auto law = plan.laws()[i];
    if (!xs[i]) return bad("missing extent", plan.extentNames()[i], ErrorRule::MissingExtent);
    if (*xs[i] < 0) return bad("negative extent", plan.extentNames()[i], ErrorRule::NegativeExtent);
    const auto n = static_cast<uint64_t>(*xs[i]);
    if (n < law.minimum || n > law.maximum || n % law.multiple)
      return bad("extent violates declared domain", plan.extentNames()[i], ErrorRule::OverflowExtent);
  }
  auto axis = [&](const GridAxisRule& g) {
    return static_cast<uint32_t>(groups(g, g.extent ? static_cast<uint64_t>(*xs[*g.extent]) : 0));
  };
  ResolvedPlanDispatch out;
  for (const auto& k : plan.kernels()) {
    const auto gx = axis(k.grid_x), gy = axis(k.grid_y), gz = axis(k.grid_z);
    std::vector<ResolvedScalarArg> scalars;
    for (const auto& b : k.bindings) {
      if (const auto* c = std::get_if<ScalarConstArg>(&b.payload)) scalars.push_back({b.slot, c->value});
      if (const auto* se = std::get_if<ScalarExtentArg>(&b.payload)) {
        const auto n = *xs[se->extent_idx];
        scalars.push_back({b.slot, se->kind == ScalarKind::U32 ? ScalarValue{static_cast<uint32_t>(n)}
                                 : se->kind == ScalarKind::U64 ? ScalarValue{static_cast<uint64_t>(n)}
                                 : ScalarValue{n}});
      }
    }
    if (!gx || !gy || !gz) {
      if (gx || gy || gz) return bad("inconsistent empty dispatch", k.id, ErrorRule::InvalidLayout);
      for (const auto& b : k.bindings) {
        const auto* arg = std::get_if<BufferArg>(&b.payload);
        if (arg && arg->access != BindingAccess::ReadOnly &&
            plan.allocations()[plan.views()[arg->view_idx].alloc_idx].byte_size)
          return bad("empty dispatch would expose stale bytes", k.id, ErrorRule::InvalidLayout);
      }
      out.per_topo_kernel.emplace_back(EmptyDispatch{});
    } else {
      out.per_topo_kernel.emplace_back(LaunchDispatch{gx, gy, gz, k.tg_x, k.tg_y, k.tg_z, std::move(scalars)});
    }
  }
  return out;
}

}  // namespace idris::ml
