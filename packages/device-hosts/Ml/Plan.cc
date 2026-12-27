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
#include <cstring>
#include <sstream>
#include <unordered_map>
#include <array>
#include <numeric>
#include <unordered_set>

// Borrowed-byte API. No managed Idris buffer crosses this boundary.
extern "C" void idris_rt_chez_kt128_init(uint8_t*, size_t, int64_t);
extern "C" void idris_rt_chez_kt128_update(uint8_t*, size_t, const uint8_t*, size_t, int64_t, int64_t);
extern "C" void idris_rt_chez_kt128_finalize(uint8_t*, size_t, uint8_t*, size_t);

namespace idris::ml {

std::string formatError(const PlanError& err) {
  std::ostringstream os;
  os << "unsupported/error [why=" << errorRuleName(err.why)
     << "] where=" << err.where << " what=" << err.what
     << " guidance=" << err.guidance;
  return os.str();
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
  // Do not materialize virtual holes from a claimed dense receipt.
  bool sparse() const {
#ifdef SEEK_HOLE
    auto hole = ::lseek(fd,0,SEEK_HOLE);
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
      auto got = ::pread(fd,dst+done,len-done,static_cast<off_t>(offset+done));
      if (got < 0 && errno == EINTR) continue;
      if (got <= 0) return false;
      done += static_cast<size_t>(got);
    }
    return current();
  }
};

namespace {

auto bad(const std::string& what, std::string where = "GPUPlan",
         ErrorRule rule = ErrorRule::ParseSyntax) {
  return std::unexpected(PlanError{what, std::move(where), rule,
      "regenerate from the checked producer and supply its trusted digest"});
}

using Bytes = std::string_view;
using Digest = std::array<uint8_t,32>;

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
  constexpr char alphabet[] = "0123456789abcdef";
  std::string out;
  for (auto x : d) { out += alphabet[x >> 4]; out += alphabet[x & 15]; }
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

// Errors stick to the section. A failed extraction never advances beyond it.
struct Cursor {
  Bytes rest;
  bool ok = true;
  Bytes take(uint64_t n) {
    if (!ok || n > rest.size()) { ok = false; return {}; }
    auto result = rest.substr(0, n);
    rest.remove_prefix(n);
    return result;
  }
  uint8_t byte() {
    auto s = take(1);
    return ok ? static_cast<uint8_t>(s[0]) : 0;
  }
  uint32_t n() {
    uint32_t x = 0;
    for (unsigned i = 0; i < 32; i += 8) x |= uint32_t{byte()} << i;
    return x;
  }
  uint64_t q() {
    const uint64_t lo = n();
    return lo | (uint64_t{n()} << 32);
  }
  uint64_t size() {
    const uint64_t x = q();
    if (x > INT64_MAX) ok = false;
    return ok ? x : 0;
  }
  uint32_t count(size_t minimum) {
    uint32_t c = n();
    if (c > rest.size() / minimum) ok = false;
    return ok ? c : 0;
  }
  std::string text() {
    auto s = take(n());
    if (s.empty() || !utf8(s)) ok = false;
    return std::string(s);
  }
  bool done() const { return ok && rest.empty(); }
};

// Check the same envelope for in-memory input and before loading a file.
struct Envelope {
  std::array<uint64_t,5> sizes;
  const Product* product;
  uint64_t features;
  std::array<uint8_t,32> requests, build;
};

bool validSchedule(std::string_view name, uint64_t features) {
  constexpr std::array<std::string_view, 9> modes = {
      "tiled_mma", "group_per_row", "single_group", "warp_per_row",
      "global_reduce", "element_1d", "element_2d", "scalar", "strict"};
  return std::ranges::find(modes, name) != modes.end() &&
         (name == "tiled_mma") == ((features & 0xbu) != 0u);
}

std::expected<Envelope, PlanError> envelope(
    Cursor& h, uint64_t length, Bytes expected_requests = {}, Bytes expected_build = {}) {
  if (length < 176 || length > INT64_MAX || h.take(4) != "GPUP" || h.n() != 2 || h.q() != length)
    return bad("invalid GPUP magic, version, flags or total length");
  Envelope header{};
  uint64_t tail = length - 176;
  for (auto& size : header.sizes) {
    size = h.size();
    if (size > tail) return bad("section exceeds GPUPlan length");
    tail -= size;
  }
  if (tail) return bad("trailing bytes");
  const auto target = h.byte();
  header.product = productFor(static_cast<Profile>(h.byte()));
  if (!header.product || header.product->target != target || h.byte() != header.product->language ||
      h.byte() != 0 || h.n() != 19) return bad("wrong GPU profile, language or wire");
  header.features = h.q();
  if ((header.features & header.product->features) != header.features || h.q() != 1)
    return bad("unsupported GPU features or credits");
  const auto req = h.take(32), bld = h.take(32);
  if (req.find_first_not_of('\0') == Bytes::npos || bld.find_first_not_of('\0') == Bytes::npos)
    return bad("missing producer identity");
  std::memcpy(header.requests.data(), req.data(), 32);
  std::memcpy(header.build.data(), bld.data(), 32);
  if (!expected_requests.empty() && hex(header.requests) != expected_requests)
    return bad("untrusted requests digest pin");
  if (!expected_build.empty() && hex(header.build) != expected_build)
    return bad("untrusted build digest pin");
  return header;
}

bool named(std::unordered_set<std::string>& names, const std::string& name) {
  return !name.empty() && names.insert(name).second;
}

bool checkedAddU64(uint64_t a, uint64_t b, uint64_t& out) { return !__builtin_add_overflow(a, b, &out); }
bool checkedMulU64(uint64_t a, uint64_t b, uint64_t& out) { return !__builtin_mul_overflow(a, b, &out); }

bool isPowerOfTwo(uint64_t v) { return v != 0u && (v & (v - 1u)) == 0u; }

bool parseU64Strict(std::string_view sv, uint64_t& out) {
  const auto [p,ec] = std::from_chars(sv.data(),sv.data()+sv.size(),out);
  return ec == std::errc{} && p == sv.data()+sv.size();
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
    if (!parseU64Strict(src.substr(start, pos - start), v)) return std::nullopt;
    return v;
  }
};

// Parse one directory per verified shard. A duplicate tensor or overlapping
// range cannot hide behind a hit, even if a caller wants just one name.
struct SafetensorsTensorInfo {
  DType dtype = DType::BF16;
  uint64_t file_offset = 0;
  uint64_t byte_length = 0;
};
using Directory = std::unordered_map<std::string,SafetensorsTensorInfo>;
std::expected<Directory, PlanError> directory(Bytes image, uint64_t len, const std::string& path) {
  const auto corrupt = [&]() { return bad("invalid safetensors header or slice", path, ErrorRule::SafetensorsIo); };
  Cursor head{image};
  auto body = head.take(head.size());
  if (!head.ok || body.empty() || body.size() > 64u * 1024u * 1024u || !utf8(body)) return corrupt();
  const auto n = body.size();
  JsonCursor cur{body};
  Directory table;
  std::unordered_set<std::string> names;
  std::vector<std::pair<uint64_t,uint64_t>> spans;
  if (!cur.consume('{')) return corrupt();
  do {
    auto key = cur.parseString();
    if (!key || !named(names,*key) || !cur.consume(':') || !cur.consume('{')) return corrupt();
    if (*key == "__metadata__") {
      if (!cur.consume('}')) {
        do {
          if (!cur.parseString() || !cur.consume(':') || !cur.parseString()) return corrupt();
        } while (cur.consume(','));
        if (!cur.consume('}')) return corrupt();
      }
      continue;
    }
    std::optional<DType> dtype;
    std::optional<uint64_t> begin, end;
    uint64_t elements = 1;
    bool shaped = false;
    do {
      const auto field = cur.parseString();
      if (!field || !cur.consume(':')) return corrupt();
      if (*field == "dtype" && !dtype) {
        auto value = cur.parseString();
        if (!value || !(dtype = parseSafetensorsDType(*value))) return corrupt();
      } else if (*field == "shape" && !shaped) {
        shaped = true;
        if (!cur.consume('[')) return corrupt();
        if (!cur.consume(']')) {
          do {
            auto d = cur.parseU64();
            if (!d || !checkedMulU64(elements,*d,elements)) return corrupt();
          } while (cur.consume(','));
          if (!cur.consume(']')) return corrupt();
        }
      } else if (*field == "data_offsets" && !begin) {
        if (!cur.consume('[') || !(begin = cur.parseU64()) || !cur.consume(',') ||
            !(end = cur.parseU64()) || !cur.consume(']')) return corrupt();
      } else return corrupt();
    } while (cur.consume(','));
    uint64_t bytes = 0;
    if (!cur.consume('}') || !dtype || !shaped || !begin || !end || *begin > *end ||
        *end > len-8-n || !checkedMulU64(elements,dtypeInfo(*dtype).elem_bytes,bytes) ||
        bytes != *end - *begin) return corrupt();
    spans.emplace_back(*begin,*end);
    table.emplace(*key,SafetensorsTensorInfo{*dtype,8+n+*begin,bytes});
  } while (cur.consume(','));
  if (!cur.consume('}')) return corrupt();
  cur.skipWs();
  std::ranges::sort(spans);
  uint64_t next = 0;
  for (auto [start,end] : spans) {
    if (start != next) return corrupt();
    next = end;
  }
  if (cur.pos != body.size() || next != len-8-n) return corrupt();
  return table;
}

struct Param { uint8_t kind, type, access; uint64_t alignment; };

uint64_t groups(const GridAxisRule& g, uint64_t extent) {
  return g.extent ? extent/g.value + (extent%g.value != 0) : g.value;
}

}  // namespace

std::expected<ValidatedPlan, PlanError> ValidatedPlan::decode(
    Bytes bytes, Bytes expected, const std::filesystem::path& dir,
    Bytes expected_requests, Bytes expected_build) {
  if (bytes.size() < 176 || bytes.size() > INT64_MAX || expected.size() != 64)
    return bad("missing trusted digest or truncated GPUPlan");
  Cursor h{bytes};
  auto header = envelope(h,bytes.size(),expected_requests,expected_build);
  if (!header) return std::unexpected(header.error());
  const auto& [sizes,product,features,req_digest,bld_digest] = *header;
  const auto req_hex = hex(req_digest), bld_hex = hex(bld_digest);
  const auto body = digest(bytes.substr(0,144), bytes.substr(176));
  if (!h.ok || hex(body) != expected || std::memcmp(h.take(32).data(), body.data(), 32))
    return bad("untrusted GPUPlan digest");
  Cursor a{h.take(sizes[0])}, v{h.take(sizes[1])}, c{h.take(sizes[2])},
         d{h.take(sizes[3])}, e{h.take(sizes[4])};
  if (!h.done()) return bad("invalid section lengths");

  ValidatedPlan vp;
  vp.requests_digest_ = req_hex;
  vp.build_digest_ = bld_hex;
  auto& plan = vp.plan_;
  plan.profile = product->profile;
  const bool metal = product->language == 1;
  plan.name = a.text();
  auto& allocs = plan.allocations;
  auto& resolved = vp.resolved_allocs_;
  struct Shard { uint64_t size; Bytes key; size_t image; Directory table; };
  std::unordered_map<std::string,Shard> shards;
  std::unordered_set<std::string> seen;
  const auto n_allocs = a.count(23);
  for (AllocIdx i = 0; i < n_allocs; ++i) {
    auto& x = allocs.emplace_back();
    x.id = a.text();
    const uint8_t role = a.byte();
    x.byte_size = a.size();
    x.alignment = a.size();
    const auto backing = a.byte();
    if (!a.ok || !named(seen,x.id) || !role || role > 5 || !isPowerOfTwo(x.alignment))
      return bad("invalid storage, alignment or duplicate name",x.id);
    x.role = static_cast<BufferRole>(role-1);
    ResolvedAlloc r{i,i,0,0,false};
    switch (backing) {
      case 1: break;
      case 2:
      case 5: {
        uint64_t key;
        if ((role != 1 && role != 3) ||
            (backing == 5 && (!parseU64Strict(x.id,key) || std::to_string(key) != x.id)))
          return bad("invalid caller backing",x.id);
        x.backing = CallerSupplied{backing == 5};
        break;
      }
      case 6: {
        const auto rel = a.text();
        const std::filesystem::path relp(rel);
        if (rel.empty() || relp.is_absolute() ||
            std::ranges::any_of(relp, [](const auto& part) { return part == ".."; }))
          return bad("invalid safetensors path", x.id, ErrorRule::SafetensorsIo);
        const auto file = (dir / relp).string();
        const auto len = a.size();
        const auto key = a.take(32);
        const auto tensor = a.text();
        if (!a.ok || role != 1 || len < 8 || key.find_first_not_of('\0') == Bytes::npos)
          return bad("invalid safetensors binding",x.id);
        auto [it,fresh] = shards.try_emplace(file);
        auto& shard = it->second;
        if (fresh) {
          PinnedShard source(file);
          if (!source.current() || source.identity.st_size != static_cast<int64_t>(len) || source.sparse())
            return bad("safetensors file size mismatch",file,ErrorRule::SafetensorsIo);
          std::unique_ptr<char[]> data(new (std::nothrow) char[len]);
          if (!data || !source.read(data.get(),len))
            return bad("cannot capture safetensors",file,ErrorRule::SafetensorsIo);
          const Bytes image(data.get(),len);
          if (std::memcmp(digest(image).data(),key.data(),32))
            return bad("safetensors digest mismatch",file,ErrorRule::SafetensorsIo);
          auto meta = directory(image,len,file);
          if (!meta) return std::unexpected(meta.error());
          shard = {len,key,vp.weights_.size(),std::move(*meta)};
          vp.weights_.push_back(std::move(data));
        } else if (len != shard.size || key != shard.key)
          return bad("conflicting safetensors identity",file,ErrorRule::SafetensorsIo);
        const auto item = shard.table.find(tensor);
        if (item == shard.table.end()) return bad("missing tensor",file,ErrorRule::UnknownReference);
        const auto& info = item->second;
        if (info.byte_length != x.byte_size) return bad("safetensors size mismatch",x.id);
        x.backing = SafetensorsSlice{file,info.file_offset,x.byte_size,info.dtype,shard.image};
        break;
      }
      case 4: {
        const auto parent = a.n();
        const auto off = a.size();
        if (!a.ok || parent >= i || x.role != allocs[parent].role || role == 4 ||
            off > allocs[parent].byte_size || x.byte_size > allocs[parent].byte_size - off)
          return bad("invalid or oversized alias",x.id,ErrorRule::AliasOutOfBounds);
        r.root_alloc_idx = resolved[parent].root_alloc_idx;
        r.phys_byte_offset = resolved[parent].phys_byte_offset + off;
        if (r.phys_byte_offset % x.alignment) return bad("misaligned alias",x.id,ErrorRule::InvalidAlignment);
        r.is_alias = true;
        auto& root = allocs[r.root_alloc_idx];
        root.alignment = std::max(root.alignment,x.alignment);
        x.backing = AliasOf{parent,off};
        break;
      }
      default: return bad("unknown backing",x.id);
    }
    resolved.push_back(r);
  }
  if (!a.done()) return bad("storage framing");

  seen.clear();
  const auto n_views = v.count(56);
  for (ViewIdx i = 0; i < n_views; ++i) {
    auto& x = plan.views.emplace_back();
    x.id = v.text();
    x.alloc_idx = v.n();
    const auto type = v.byte(), trans = v.byte();
    x.access = v.byte();
    if (!named(seen,x.id) || x.alloc_idx >= n_allocs || !type || type > 7 ||
        (metal && type == 4) || trans > 1 || !x.access || x.access > 3 || v.n() != 2)
      return bad("invalid view metadata",x.id,ErrorRule::InvalidLayout);
    x.dtype = static_cast<DType>(type - 1);
    x.transposed = trans != 0;
    x.byte_offset = v.size();
    x.rows = v.size();
    x.cols = v.size();
    const uint64_t rs = v.size(), cs = v.size(), unit = dtypeInfo(x.dtype).elem_bytes;
    const auto& storage = allocs[x.alloc_idx];
    const auto& root = allocs[resolved[x.alloc_idx].root_alloc_idx];
    if (auto* st = std::get_if<SafetensorsSlice>(&root.backing); st && x.dtype != st->dtype)
      return bad("safetensors dtype mismatch",x.id);
    if (!v.ok || rs % unit || cs % unit || x.byte_offset % unit || storage.byte_size % unit ||
        storage.alignment < unit || x.byte_offset > storage.byte_size)
      return bad("invalid view units or bounds",x.id,ErrorRule::InvalidLayout);
    x.row_stride_elems = rs / unit;
    x.col_stride_elems = cs / unit;
    if ((x.access & 2) && (storage.role == BufferRole::ReadOnlyWeight || storage.role == BufferRole::CallerInput))
      return bad("write to read-only storage",x.id,ErrorRule::ReadOnlyWriteViolation);
    if (x.rows && x.cols) {
      uint64_t rows, cols, span;
      if (!checkedMulU64(rs,x.rows-1,rows) || !checkedMulU64(cs,x.cols-1,cols) ||
          !checkedAddU64(rows,cols,span) || !checkedAddU64(span,unit,span) ||
          span > storage.byte_size - x.byte_offset)
        return bad("view outside storage",x.id,ErrorRule::InvalidLayout);
      if (x.access & 2) {
        const auto gcd = std::gcd(rs,cs);
        if ((x.rows > 1 && !rs) || (x.cols > 1 && !cs) ||
            (gcd && x.rows > cs/gcd && x.cols > rs/gcd))
          return bad("non-injective write",x.id,ErrorRule::InvalidLayout);
      }
    }
  }
  if (!v.done()) return bad("view framing");
  const auto whole = [&](const ViewSpec& x) {
    uint64_t count, size;
    return !x.byte_offset && x.dense() && checkedMulU64(x.rows,x.cols,count) &&
           checkedMulU64(count,dtypeInfo(x.dtype).elem_bytes,size) && size == allocs[x.alloc_idx].byte_size;
  };

  const auto n_programs = c.count(88);
  std::vector<std::vector<Param>> params(n_programs);
  std::vector<bool> used(n_programs);
  std::unordered_set<Bytes> definitions;
  uint64_t required = 0;
  for (uint32_t i = 0; i < n_programs; ++i) {
    const Bytes before = c.rest;
    auto& program = plan.programs.emplace_back();
    program.entry = c.text();
    auto advertised = c.take(32), data = c.take(c.size());
    if (!c.ok || data.empty() || !utf8(data) || program.entry.empty())
      return bad("invalid code or entry");
    auto key = digest(data);
    if (std::memcmp(advertised.data(),key.data(),32)) return bad("kernel code digest mismatch");
    // The wire authenticates emitted bytes. Cache exactly the unit given to
    // the platform compiler, including the fixed arithmetic policy.
    if (metal) program.source = "#pragma clang fp contract(off)\n";
    program.source += data;
    program.digest = hex(metal ? digest(program.source) : key);
    program.numeric = c.byte();
    program.features = c.q();
    required |= program.features;
    program.schedule = c.text();
    if (!validSchedule(program.schedule, program.features) || c.n()!=32)
      return bad("invalid schedule or SIMD width", program.entry);
    program.static_scratch = c.size();
    program.dynamic_scratch = c.size();
    program.registers = c.n();
    if (!c.ok || program.numeric > 31 || (program.numeric > 3 && (program.numeric & 3) != 3) ||
        (metal && program.registers) || (!metal && (!program.registers || program.registers > 255)) ||
        ((program.features & 0xbu) && (program.numeric & 3) != 3))
      return bad("invalid numerical policy or resources",program.entry);
    const auto count = c.count(11);
    if (metal && count > 31) return bad("too many Metal slots",program.entry,ErrorRule::BindingConflict);
    for (uint32_t j = 0; j < count; ++j) {
      const Param p{c.byte(),c.byte(),c.byte(),c.size()};
      const bool buf = p.kind == 1;
      const bool scalar = p.type == 5 || p.type == 8 || p.type == 9 || (p.type == 1 && p.kind == 2);
      const auto unit = buf && p.type && p.type <= 7 ?
          dtypeInfo(static_cast<DType>(p.type-1)).elem_bytes : p.type == 5 || p.type == 9 ? 8u : 4u;
      if (!c.ok || !isPowerOfTwo(p.alignment) ||
          !(buf ? p.type && p.type <= 7 && p.access && p.access <= 3 && p.alignment >= unit
                : (p.kind == 2 || p.kind == 3) && scalar && !p.access && p.alignment == unit))
        return bad("invalid argument declaration",program.entry,ErrorRule::BindingConflict);
      params[i].push_back(p);
    }
    if (!c.ok || !definitions.insert(before.substr(0,before.size()-c.rest.size())).second)
      return bad("truncated or duplicate program",program.entry);
  }
  if (!c.done() || required != features) return bad("kernel framing or feature mismatch");

  seen.clear();
  const auto n_extents = d.count(29);
  for (uint32_t i = 0; i < n_extents; ++i) {
    auto name = d.text();
    ExtentLaw law{d.size(),d.size(),d.size()};
    if (!d.ok || !named(seen,name) || law.maximum < law.minimum || !law.multiple)
      return bad("invalid or duplicate extent",name);
    plan.extent_names.push_back(std::move(name));
    plan.laws.push_back(law);
  }
  seen.clear();
  const auto n_kernels = d.count(54);
  std::vector<uint8_t> access(n_views);
  std::vector<bool> indexed_output(n_allocs);
  for (KernelIdx i = 0; i < n_kernels; ++i) {
    auto& k = plan.kernels.emplace_back();
    k.id = d.text();
    k.program = d.n();
    const auto mode = d.byte();
    if (!d.ok || !named(seen,k.id) || k.program >= n_programs || !mode || mode > 2)
      return bad("invalid dispatch identity",k.id);
    const auto& program = plan.programs[k.program];
    used[k.program] = true;
    k.base = mode == 1 ? AddressBase::IndexedStorage : AddressBase::DenseView;
    if (mode == 1 && program.dynamic_scratch) return bad("indexed dynamic scratch",k.id);
    for (auto left = d.count(4); left; --left) {
      auto j = d.n();
      if (j >= i || (!k.depends_on.empty() && k.depends_on.back() >= j))
        return bad("dependencies must be sorted earlier dispatches",k.id,ErrorRule::DagCycle);
      k.depends_on.push_back(j);
    }
    for (auto* g : {&k.grid_x,&k.grid_y,&k.grid_z}) {
      const auto tag = d.byte();
      if (tag == 2) {
        g->extent = d.n();
        if (*g->extent >= n_extents) return bad("invalid grid extent",k.id);
      } else if (tag != 1) return bad("unknown grid rule",k.id);
      g->value = d.size();
      if (tag == 2 && !g->value) return bad("zero grid divisor",k.id,ErrorRule::InvalidDivisor);
    }
    k.tg_x = d.n();
    k.tg_y = d.n();
    k.tg_z = d.n();
    if (!k.tg_x || !k.tg_y || !k.tg_z) return bad("zero team",k.id,ErrorRule::ZeroBlockDim);
    if (!metal && (k.tg_z > 64 || uint64_t{k.tg_x} * k.tg_y > 1024u / k.tg_z ||
        groups(k.grid_y, k.grid_y.extent ? plan.laws[*k.grid_y.extent].maximum : 0) > 65535u ||
        groups(k.grid_z, k.grid_z.extent ? plan.laws[*k.grid_z.extent].maximum : 0) > 65535u))
      return bad("PTX block or grid limit exceeded", k.id, ErrorRule::ThreadgroupExceeded);
    const auto fits = [&](const GridAxisRule& g, uint32_t team) {
      return groups(g,g.extent ? plan.laws[*g.extent].maximum : 0) <= UINT32_MAX/team;
    };
    if (!fits(k.grid_x,k.tg_x) || !fits(k.grid_y,k.tg_y) || !fits(k.grid_z,k.tg_z))
      return bad("grid overflow",k.id,ErrorRule::OverflowExtent);
    for (auto p : params[k.program]) {
      KernelBinding arg;
      arg.slot = static_cast<uint32_t>(k.bindings.size());
      if (p.kind == 1) {
        const auto ref = d.n();
        if (ref >= n_views) return bad("invalid view binding",k.id,ErrorRule::BindingConflict);
        const auto& view = plan.views[ref];
        if (mode == 2 && !view.dense())
          return bad("session requires contiguous row-major storage",view.id,ErrorRule::InvalidLayout);
        if ((p.access & 2) && !(view.access & 2))
          return bad("write on read-only view",view.id,ErrorRule::ReadOnlyWriteViolation);
        if (p.type-1 != static_cast<int>(view.dtype) || (p.access & view.access) != p.access ||
            p.alignment > allocs[view.alloc_idx].alignment ||
            vp.bindingOffset(k,ref) % p.alignment)
          return bad("view and parameter disagree",view.id,ErrorRule::BindingConflict);
        access[ref] |= p.access;
        arg.payload = BufferArg{ref,static_cast<BindingAccess>(p.access-1)};
      } else if (p.kind == 2) {
        const auto bits = d.q();
        if (p.alignment == 4 && bits > UINT32_MAX) return bad("unused high scalar bits",k.id);
        const auto lo = static_cast<uint32_t>(bits);
        if (p.type == 1) arg.payload = ScalarConstArg{std::bit_cast<float>(lo)};
        if (p.type == 5) arg.payload = ScalarConstArg{std::bit_cast<int64_t>(bits)};
        if (p.type == 8) arg.payload = ScalarConstArg{lo};
        if (p.type == 9) arg.payload = ScalarConstArg{bits};
      } else {
        const auto idx = d.n();
        if (idx >= n_extents || (p.type == 8 && plan.laws[idx].maximum > UINT32_MAX))
          return bad("invalid extent binding",k.id);
        arg.payload = ScalarExtentArg{idx,p.type == 8 ? ScalarKind::U32 :
                                          p.type == 9 ? ScalarKind::U64 : ScalarKind::I64};
      }
      k.bindings.push_back(std::move(arg));
    }
    if (k.base == AddressBase::IndexedStorage) {
      // The indexed convention has a read-only prefix, fresh whole outputs
      // with one common row extent, then at most that signed count by value.
      std::optional<uint64_t> rows;
      if (n_extents) return bad("indexed launch cannot import extents",k.id,ErrorRule::BindingConflict);
      for (const auto& b : k.bindings) {
        if (const auto* arg = std::get_if<BufferArg>(&b.payload)) {
          const auto& x = plan.views[arg->view_idx];
          const auto& allocation = allocs[x.alloc_idx];
          if (arg->access == BindingAccess::ReadOnly && !rows &&
              (allocation.role == BufferRole::CallerInput || allocation.role == BufferRole::ReadOnlyWeight))
            continue;
          if (arg->access != BindingAccess::WriteOnly || allocation.role != BufferRole::CallerOutput ||
              indexed_output[x.alloc_idx] || (rows && *rows != x.rows) || !whole(x))
            return bad("indexed output binding",k.id,ErrorRule::BindingConflict);
          indexed_output[x.alloc_idx] = true;
          rows = x.rows;
        } else {
          const auto* cst = std::get_if<ScalarConstArg>(&b.payload);
          const auto* n = cst ? std::get_if<int64_t>(&cst->value) : nullptr;
          if (!n || &b != &k.bindings.back() || !rows || *n != static_cast<int64_t>(*rows))
            return bad("indexed row count mismatch",k.id,ErrorRule::BindingConflict);
        }
      }
      if (!rows) return bad("missing indexed result",k.id,ErrorRule::BindingConflict);
    }
    if (!d.ok || d.byte() != 1) return bad("invalid dispatch completion",k.id);
  }
  if (!d.done() || std::ranges::find(used,false) != used.end() || (!n_kernels && n_extents))
    return bad("dispatch framing or unused program");
  for (const auto& x : allocs) {
    if (n_kernels && x.byte_size && (x.role == BufferRole::ReadOnlyWeight ||
        x.role == BufferRole::CallerInput) && std::holds_alternative<ZeroInit>(x.backing))
      return bad("missing backing for nonempty input",x.id);
    if (!n_kernels && !std::holds_alternative<ZeroInit>(x.backing))
      return bad("empty plan must not request payloads",x.id);
  }

  std::vector<bool> exported(n_allocs), checked(n_allocs);
  std::optional<ViewIdx> prev;
  for (auto count = e.count(5); count; --count) {
    const auto idx = e.n();
    if (idx >= n_views || e.byte() != 1 || (prev && idx <= *prev))
      return bad("duplicate, unordered or invalid export");
    prev = idx;
    const auto& x = plan.views[idx];
    const auto id = x.alloc_idx;
    if (allocs[id].role != BufferRole::CallerOutput || exported[id] || !(x.access & 2) ||
        !whole(x) || (allocs[id].byte_size && !(access[idx] & 2)))
      return bad("invalid or unwritten output",x.id);
    exported[id] = true;
  }
  if (!prev) return bad("missing output export");
  for (AllocIdx i = 0; i < n_allocs; ++i)
    if (allocs[i].role == BufferRole::CallerOutput && !exported[i]) return bad("missing export",allocs[i].id);
  for (auto count = e.count(13); count; --count) {
    const auto tag = e.byte();
    const auto idx = e.n();
    const auto limit = e.size();
    if (!e.ok || idx >= n_views || !tag || tag > 2) return bad("invalid index obligation");
    const auto& x = plan.views[idx];
    const auto id = x.alloc_idx;
    if (x.dtype != DType::I64 || !whole(x) || x.access != 1 || checked[id] ||
        !std::holds_alternative<CallerSupplied>(allocs[id].backing))
      return bad("invalid index slot",x.id);
    checked[id] = true;
    plan.checks.push_back({id,tag == 1,limit});
  }
  if (!e.done()) return bad("export framing");
  // Sorted predecessor IDs prove acyclicity. Walk ancestors on demand in
  // linear space, avoiding an attacker-controlled square matrix.
  std::vector<KernelIdx> stack;
  std::vector<KernelIdx> chain(n_kernels);
  for (KernelIdx i = 0; i < n_kernels; ++i) {
    const auto& deps = plan.kernels[i].depends_on;
    chain[i] = !deps.empty() && deps.back()+1 == i ? chain[i-1] : i;
  }
  std::vector<uint64_t> visited(n_kernels);
  uint64_t mark = 0;
  auto ordered = [&](KernelIdx u, KernelIdx z) {
    if (u >= z) return false;
    if (u >= chain[z]) return true;
    ++mark;
    stack.clear();
    stack.push_back(z);
    while (!stack.empty()) {
      auto node = stack.back();
      stack.pop_back();
      for (auto pred : plan.kernels[node].depends_on) {
        if (pred == u) return true;
        if (pred > u && visited[pred] != mark) {
          visited[pred] = mark;
          stack.push_back(pred);
        }
      }
    }
    return false;
  };
  struct Access { KernelIdx kernel; uint64_t begin, end; bool writes, dense; };
  std::vector<std::vector<Access>> accesses(n_allocs);
  std::vector<std::vector<KernelIdx>> users(n_allocs);
  for (KernelIdx i = 0; i < n_kernels; ++i) {
    const auto& k = plan.kernels[i];
    for (const auto& b : k.bindings) {
      const auto* arg = std::get_if<BufferArg>(&b.payload);
      if (!arg) continue;
      const auto& x = plan.views[arg->view_idx];
      if (!x.rows || !x.cols) continue;
      const auto& ra = resolved[x.alloc_idx];
      const auto root = ra.root_alloc_idx;
      if (allocs[root].role == BufferRole::ReadOnlyWeight || allocs[root].role == BufferRole::CallerInput)
        continue;
      if (users[root].empty() || users[root].back() != i) users[root].push_back(i);
      const uint64_t begin = ra.phys_byte_offset + x.byte_offset;
      const uint64_t end = begin + ((x.rows-1)*x.row_stride_elems +
              (x.cols-1)*x.col_stride_elems + 1) * dtypeInfo(x.dtype).elem_bytes;
      const bool writes = arg->access != BindingAccess::ReadOnly;
      auto& prior = accesses[root];
      for (const auto& t : prior)
        if ((writes || t.writes) && begin < t.end && t.begin < end && !ordered(t.kernel,i))
          return bad("unordered overlapping mutable bindings",x.id,ErrorRule::BindingConflict);
      // Pooled bytes can contain another scratch lifetime. No stale read
      // may depend on allocation order or on an earlier call.
      if (allocs[root].role == BufferRole::ScratchWorkspace && arg->access != BindingAccess::WriteOnly) {
        uint64_t covered = begin;
        while (covered < end) {
          uint64_t next = covered;
          for (const auto& t : prior)
            if (t.writes && t.dense && t.begin <= covered) next = std::max(next,t.end);
          if (next == covered) return bad("scratch read without covering write",x.id);
          covered = next;
        }
      }
      prior.push_back({i,begin,end,writes,x.dense()});
    }
  }
  for (ViewIdx i = 0; i < n_views && n_kernels; ++i) {
    const auto& x = plan.views[i];
    if (x.dtype == DType::I64 && x.access == 1 && !checked[x.alloc_idx])
      return bad("missing index validation",x.id);
    if (x.access != access[i]) return bad("inconsistent view access",x.id,ErrorRule::BindingConflict);
  }
  const auto before = [&](AllocIdx x, AllocIdx y) {
    if (users[x].empty() || users[y].empty()) return false;
    for (auto u : users[x])
      for (auto z : users[y]) if (!ordered(u,z)) return false;
    return true;
  };
  // Allocate each owning root once. A pooled slot is reusable only if all
  // physically overlapping lifetimes are already ordered by the program.
  auto& pools = vp.physical_buffers_;
  for (AllocIdx i = 0; i < n_allocs; ++i) {
    auto& r = resolved[i];
    if (r.is_alias) { r.phys_buf_idx = resolved[r.root_alloc_idx].phys_buf_idx; continue; }
    const auto& x = allocs[i];
    auto pool = pools.end();
    if (x.role == BufferRole::ScratchWorkspace) {
      bool best_fits = false;
      uint64_t best_diff = UINT64_MAX;
      for (auto it = pools.begin(); it != pools.end(); ++it) {
        if (it->role != x.role || !std::ranges::all_of(it->member_allocs,[&](AllocIdx j) {
              return before(i,j) || before(j,i);
            })) continue;
        const bool fits = it->byte_size >= x.byte_size;
        const uint64_t diff = fits ? it->byte_size - x.byte_size : x.byte_size - it->byte_size;
        if (pool == pools.end() || (fits && !best_fits) || (fits == best_fits && diff < best_diff)) {
          pool = it;
          best_fits = fits;
          best_diff = diff;
        }
      }
    }
    if (pool == pools.end()) {
      r.phys_buf_idx = static_cast<PhysBufIdx>(pools.size());
      pools.push_back({r.phys_buf_idx,x.role,x.byte_size,x.alignment,{i}});
    } else {
      r.phys_buf_idx = pool->phys_idx;
      pool->byte_size = std::max(pool->byte_size,x.byte_size);
      pool->alignment = std::max(pool->alignment,x.alignment);
      pool->member_allocs.push_back(i);
    }
  }
  return vp;
}

std::expected<ValidatedPlan, PlanError> readPlan(
    const std::filesystem::path& path, Bytes expected,
    Bytes expected_requests, Bytes expected_build) {
  PinnedShard file(path.string());
  if (!file.current() || file.identity.st_size < 176 || expected.size() != 64)
    return bad("invalid GPUPlan file or trusted digest",path.string());
  // Validate the envelope before allocating a buffer for a potentially sparse file.
  std::array<char,176> header;
  if (!file.read(header.data(),header.size())) return bad("truncated GPUP header");
  Cursor h{Bytes(header.data(),header.size())};
  const auto length = static_cast<uint64_t>(file.identity.st_size);
  auto parsed = envelope(h,length,expected_requests,expected_build);
  if (!parsed) return std::unexpected(parsed.error());
  Digest advertised;
  std::memcpy(advertised.data(),header.data()+144,advertised.size());
  if (hex(advertised) != expected) return bad("untrusted GPUPlan digest");
  if (file.sparse()) return bad("sparse GPUPlan");
  std::unique_ptr<char[]> bytes(new (std::nothrow) char[length]);
  if (!bytes) return bad("plan buffer unavailable",path.string(),ErrorRule::AllocationFailed);
  std::memcpy(bytes.get(),header.data(),header.size());
  if (!file.read(bytes.get()+header.size(),length-header.size(),header.size()))
    return bad("changed GPUPlan file");
  return ValidatedPlan::decode(Bytes(bytes.get(),length),expected,path.parent_path(),
                               expected_requests,expected_build);
}

bool ValidatedPlan::hasIndexLaw(AllocIdx idx) const {
  return std::ranges::any_of(plan_.checks,[idx](IndexLaw law) { return idx == law.alloc; });
}

bool ValidatedPlan::validPayload(AllocIdx idx, std::span<const uint8_t> bytes) const {
  if (idx >= plan_.allocations.size() || bytes.size() != plan_.allocations[idx].byte_size) return false;
  for (auto law : plan_.checks) if (idx == law.alloc) {
    uint64_t prev = 0;
    for (size_t i=0; i<bytes.size(); i+=8) {
      uint64_t x;
      std::memcpy(&x,bytes.data()+i,8);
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

std::optional<AllocIdx> ValidatedPlan::findAlloc(std::string_view id) const {
  const auto it = std::ranges::find(plan_.allocations, id, &AllocSpec::id);
  return it == plan_.allocations.end() ? std::nullopt : std::optional<AllocIdx>(static_cast<AllocIdx>(it - plan_.allocations.begin()));
}

std::optional<ExtentIdx> ValidatedPlan::findExtent(std::string_view name) const {
  const auto it = std::ranges::find(plan_.extent_names, name);
  return it == plan_.extent_names.end() ? std::nullopt : std::optional<ExtentIdx>(static_cast<ExtentIdx>(it - plan_.extent_names.begin()));
}

std::expected<ResolvedPlanDispatch, PlanError> resolvePlanDispatches(
    const ValidatedPlan& plan, const ExtentValues& extents) {
  const auto& xs = extents.values;
  if (xs.size() != plan.laws().size()) return bad("extent count mismatch");
  for (size_t i=0; i<xs.size(); ++i) {
    const auto law = plan.laws()[i];
    if (!xs[i]) return bad("missing extent",plan.extentNames()[i],ErrorRule::MissingExtent);
    if (*xs[i] < 0) return bad("negative extent",plan.extentNames()[i],ErrorRule::NegativeExtent);
    const auto n = static_cast<uint64_t>(*xs[i]);
    if (n < law.minimum || n > law.maximum || n % law.multiple)
      return bad("extent violates declared domain",plan.extentNames()[i],ErrorRule::OverflowExtent);
  }
  // The decoder checked each axis over the whole declared domain.
  auto axis = [&](const GridAxisRule& g) {
    return static_cast<uint32_t>(groups(g,g.extent ? static_cast<uint64_t>(*xs[*g.extent]) : 0));
  };
  ResolvedPlanDispatch out;
  for (const auto& k : plan.kernels()) {
    const auto gx = axis(k.grid_x), gy = axis(k.grid_y), gz = axis(k.grid_z);
    std::vector<ResolvedScalarArg> scalars;
    for (const auto& b : k.bindings) {
      if (const auto* c = std::get_if<ScalarConstArg>(&b.payload)) scalars.push_back({b.slot,c->value});
      if (const auto* se = std::get_if<ScalarExtentArg>(&b.payload)) {
        const auto n = *xs[se->extent_idx];
        ScalarValue value = n;
        if (se->kind == ScalarKind::U32) value = static_cast<uint32_t>(n);
        if (se->kind == ScalarKind::U64) value = static_cast<uint64_t>(n);
        scalars.push_back({b.slot,value});
      }
    }
    if (!gx || !gy || !gz) {
      if (gx || gy || gz) return bad("inconsistent empty dispatch",k.id,ErrorRule::InvalidLayout);
      for (const auto& b : k.bindings) {
        const auto* arg = std::get_if<BufferArg>(&b.payload);
        if (arg && arg->access != BindingAccess::ReadOnly &&
            plan.allocations()[plan.views()[arg->view_idx].alloc_idx].byte_size)
          return bad("empty dispatch would expose stale bytes",k.id,ErrorRule::InvalidLayout);
      }
      out.per_topo_kernel.emplace_back(EmptyDispatch{});
    } else {
      out.per_topo_kernel.emplace_back(LaunchDispatch{gx,gy,gz,k.tg_x,k.tg_y,k.tg_z,std::move(scalars)});
    }
  }
  return out;
}

}  // namespace idris::ml
