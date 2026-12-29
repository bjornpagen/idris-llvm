// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#include "MetalSession.h"
#include "Plan.h"
#include <algorithm>
#include <cerrno>
#include <charconv>
#include <chrono>
#include <cstdio>
#include <cstdint>
#include <fcntl.h>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <memory>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <sys/stat.h>
#include <unistd.h>
#include <utility>
#include <vector>

namespace {

using namespace idris::ml;
namespace fs = std::filesystem;
using Clock = std::chrono::steady_clock;

struct BatchSummary {
  uint64_t count = 0, total_allocs = 0, total_compiles = 0, total_weight_xfer = 0, peak_phys_footprint = 0;
  double total_gpu_ms = 0.0, total_wall_ms = 0.0;
};

double toMiB(uint64_t bytes) { return static_cast<double>(bytes) / (1024.0 * 1024.0); }
double elapsedMs(Clock::time_point t0) { return std::chrono::duration<double, std::milli>(Clock::now() - t0).count(); }

int fail(int rc, std::string_view msg) {
  std::cerr << "idris-ml-run: " << msg << "\n";
  return rc;
}
int failMsg(std::string_view msg) { return fail(1, msg); }
int usageErr(std::string_view msg) { return fail(2, msg); }
int fatal(const PlanError& e) { return failMsg("fatal: " + formatError(e)); }

void printDeviceInfo(const DeviceInfo& d) {
  std::cout << "[device] name=\"" << d.name << "\" target=" << (d.target ? d.target : "unsupported")
            << " model=" << d.model << " macOS=" << d.os_build << " sdk=" << d.sdk
            << " registry_id=0x" << std::hex << d.registry_id << std::dec
            << " unified=" << (d.has_unified_memory ? "true" : "false")
            << " working_set=" << std::fixed << std::setprecision(1) << toMiB(d.recommended_max_working_set_bytes) << " MiB"
            << " max_buf=" << toMiB(d.max_buffer_length) << " MiB"
            << " max_tg_mem=" << d.max_threadgroup_memory_length << " B"
            << " families=[Apple7:" << d.supports_apple7 << ",Apple8:" << d.supports_apple8
            << ",Apple9:" << d.supports_apple9 << ",Apple10:" << d.supports_apple10
            << ",Apple11:" << d.supports_apple11 << ",Metal3:" << d.supports_metal3
            << ",Metal4:" << d.supports_metal4 << "]\n";
}

void printCallMetrics(std::string_view label, const CallMetrics& m) {
  std::cout << "[" << label << "] allocs=" << m.allocations_made << " bytes_alloc=" << m.bytes_allocated
            << " compiles=" << m.compilations_made << " weight_xfer=" << m.weight_bytes_transferred
            << " h2d=" << m.host_to_device_bytes << " d2h=" << m.device_to_host_bytes
            << " cmdbufs=" << m.command_buffers_submitted << " dispatches=" << m.kernel_dispatches
            << " skipped_empty=" << m.kernels_skipped_empty << " cpu_waits=" << m.cpu_waits
            << " dispatch_ordinal=" << m.dispatch_ordinal
            << " compile_ms=" << std::fixed << std::setprecision(3) << m.compile_ms
            << " h2d_ms=" << m.h2d_ms
            << " gpu_ms=" << m.gpu_completed_ms
            << " d2h_ms=" << m.d2h_ms
            << " wall_ms=" << m.host_wall_ms
            << " gpu_start_s=" << std::setprecision(6) << m.gpu_start_s
            << " gpu_end_s=" << m.gpu_end_s
            << " phys_footprint=" << std::setprecision(2) << toMiB(m.phys_footprint_bytes)
            << " MiB (peak=" << toMiB(m.phys_footprint_peak_bytes) << " MiB)\n";
}

void printBatchSummary(const BatchSummary& s) {
  const double denom = s.count ? static_cast<double>(s.count) : 1.0;
  std::cout << "[batch] count=" << s.count
            << " total_gpu_ms=" << std::fixed << std::setprecision(3) << s.total_gpu_ms
            << " total_wall_ms=" << s.total_wall_ms
            << " avg_gpu_ms=" << (s.total_gpu_ms / denom) << " avg_wall_ms=" << (s.total_wall_ms / denom)
            << " total_allocs=" << s.total_allocs << " total_compiles=" << s.total_compiles
            << " total_weight_xfer=" << s.total_weight_xfer
            << " peak_phys_footprint=" << std::setprecision(2) << toMiB(s.peak_phys_footprint) << " MiB\n";
}

bool isHex64(std::string_view sv) {
  if (sv.size() != 64u) return false;
  bool nonzero = false;
  for (char c : sv) {
    const auto uc = static_cast<unsigned char>(c);
    if (!((uc >= '0' && uc <= '9') || (uc >= 'a' && uc <= 'f'))) return false;
    if (uc != '0') nonzero = true;
  }
  return nonzero;
}

constexpr uint64_t kFnvOffset64 = 0xcbf29ce484222325ULL;
constexpr uint64_t kFnvPrime64  = 0x100000001b3ULL;

uint64_t fnvByte(uint64_t h, uint8_t b) { return (h ^ static_cast<uint64_t>(b)) * kFnvPrime64; }
uint64_t fnvU64LE(uint64_t h, uint64_t v) {
  for (unsigned shift = 0; shift < 64u; shift += 8u)
    h = fnvByte(h, static_cast<uint8_t>((v >> shift) & 0xffULL));
  return h;
}

struct NamedBytes {
  std::string_view id;
  std::span<const uint8_t> data;
};

uint64_t hashNamedBuffers(std::vector<NamedBytes> items) {
  std::sort(items.begin(), items.end(), [](const NamedBytes& a, const NamedBytes& b) {
    return a.id < b.id;
  });
  uint64_t h = kFnvOffset64;
  for (const auto& item : items) {
    h = fnvU64LE(h, static_cast<uint64_t>(item.id.size()));
    for (char c : item.id) h = fnvByte(h, static_cast<uint8_t>(static_cast<unsigned char>(c)));
    h = fnvU64LE(h, static_cast<uint64_t>(item.data.size()));
    for (uint8_t b : item.data) h = fnvByte(h, b);
  }
  return h;
}

uint8_t planGrantCode(const ValidatedPlan& plan) {
  uint8_t code = 0;
  for (const auto& k : plan.kernels()) code |= plan.program(k).numeric;
  return code;
}

std::string formatReceipt(std::string_view phase, const DeviceInfo& d, const ValidatedPlan& plan,
                          std::string_view expect_plan, const CallMetrics& m, size_t outputs_dl,
                          size_t outputs_total, uint64_t inputs_hash, uint64_t outputs_hash) {
  std::ostringstream os;
  os << "[receipt] phase=" << phase
     << " target=" << (d.target ? d.target : "unsupported")
     << " registry_id=0x" << std::hex << d.registry_id << std::dec
     << " plan=" << expect_plan
     << " requests=" << plan.requestsDigest()
     << " build=" << plan.buildDigest()
     << " grant=" << static_cast<unsigned>(planGrantCode(plan))
     << " dispatch_ordinal=" << m.dispatch_ordinal
     << " dispatches=" << m.kernel_dispatches
     << " skipped_empty=" << m.kernels_skipped_empty
     << " gpu_start_s=" << std::fixed << std::setprecision(6) << m.gpu_start_s
     << " gpu_end_s=" << m.gpu_end_s
     << " compile_ms=" << std::setprecision(3) << m.compile_ms
     << " h2d_ms=" << m.h2d_ms
     << " gpu_ms=" << m.gpu_completed_ms
     << " d2h_ms=" << m.d2h_ms
     << " wall_ms=" << m.host_wall_ms
     << " h2d=" << m.host_to_device_bytes
     << " d2h=" << m.device_to_host_bytes
     << " allocs=" << m.allocations_made
     << " compiles=" << m.compilations_made
     << " outputs=" << outputs_dl << "/" << outputs_total
     << " inputs_hash=0x" << std::hex << std::setw(16) << std::setfill('0') << inputs_hash
     << " outputs_hash=0x" << std::setw(16) << std::setfill('0') << outputs_hash
     << std::setfill(' ') << std::dec << "\n";
  return os.str();
}

std::optional<std::pair<std::string_view, std::string_view>> splitEq(std::string_view sv) {
  const size_t eq = sv.find('=');
  if (eq == std::string_view::npos || !eq || eq + 1u >= sv.size()) return std::nullopt;
  return std::make_pair(sv.substr(0, eq), sv.substr(eq + 1u));
}

template <class Int>
bool parseInt(std::string_view sv, Int& out) {
  if (sv.empty()) return false;
  const auto [end, ec] = std::from_chars(sv.data(), sv.data() + sv.size(), out);
  return ec == std::errc{} && end == sv.data() + sv.size();
}

std::expected<std::ifstream, std::string> openPayload(
    const fs::path& path, uint64_t expected, const char* kind) {
  std::ifstream ifs(path, std::ios::binary | std::ios::ate);
  if (!ifs) return std::unexpected("cannot open file: " + path.string());
  const auto sz = ifs.tellg();
  if (sz < 0 || static_cast<uint64_t>(sz) != expected)
    return std::unexpected("expected a " + std::to_string(expected) + "-byte " + kind + " at " + path.string());
  if (!ifs.seekg(0)) return std::unexpected("cannot seek: " + path.string());
  return ifs;
}

bool readFileBytes(const fs::path& path, uint64_t expected, std::vector<uint8_t>& out, std::string& err) {
  auto file = openPayload(path, expected, "payload");
  if (!file) { err = file.error(); return false; }
  out.resize(expected);
  if (expected && !file->read(reinterpret_cast<char*>(out.data()), static_cast<std::streamsize>(expected))) {
    err = "failed reading bytes from: " + path.string();
    return false;
  }
  return true;
}

// Atomic same-directory publication with symlink/hardlink/case-collision guards.
class Results {
  struct Namespace {
    fs::path dir;
    std::vector<fs::path> claims;
    ~Namespace() {
      for (const auto& p : claims) unlink(p.c_str());
      if (!dir.empty()) rmdir(dir.c_str());
    }
    bool claim(const fs::path& key) {
      if (dir.empty()) {
        const auto parent = key.parent_path();
        const long sensitive = pathconf(parent.c_str(), _PC_CASE_SENSITIVE);
        std::string tmp = (parent / ".idris-ml.names.XXXXXX").string();
        if (sensitive < 0 || !mkdtemp(tmp.data())) return false;
        dir = tmp;
        if (pathconf(dir.c_str(), _PC_CASE_SENSITIVE) != sensitive) return false;
      }
      auto name = dir / key.filename();
      const int fd = open(name.c_str(), O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
      if (fd < 0) return false;
      claims.push_back(std::move(name));
      return close(fd) == 0;
    }
  };
  struct Slot {
    fs::path path;
    std::string tmp;
    bool fresh = false;
    FILE* file = nullptr;
    bool finish() { return !file || !fclose(std::exchange(file, nullptr)); }
    ~Slot() { finish(); if (!tmp.empty()) unlink(tmp.c_str()); }
  };
  using Id = std::pair<dev_t, ino_t>;
  std::map<fs::path, Slot> slots;
  std::map<Id, bool> used;
  std::map<Id, Namespace> missing;
 public:
  bool bind(const fs::path& p, bool out = false) {
    std::error_code ec;
    if (p.empty() || p.string().find('\0') != std::string::npos) return false;
    const auto key = fs::weakly_canonical(fs::absolute(p), ec);
    if (ec) return false;
    struct stat st{};
    if (!stat(key.c_str(), &st)) {
      const auto [it, fresh] = used.emplace(Id{st.st_dev, st.st_ino}, out);
      if (!fresh) return !out && !it->second;
    } else if (!out || errno != ENOENT) return false;
    if (!out) return true;
    const auto type = fs::symlink_status(p, ec).type();
    if ((type != fs::file_type::not_found && type != fs::file_type::regular) ||
        !fs::is_directory(key.parent_path(), ec) || ec) return false;
    auto& s = slots[p];
    s.path = key;
    if (type == fs::file_type::not_found) {
      struct stat parent{};
      if (stat(key.parent_path().c_str(), &parent) ||
          !missing[{parent.st_dev, parent.st_ino}].claim(key)) return false;
      s.fresh = true;
    }
    return true;
  }
  bool write(const fs::path& p, std::span<const uint8_t> bytes, bool stream = false) {
    auto& s = slots.at(p);
    if (!s.file) {
      std::string t = (s.path.parent_path() / ".idris-ml.XXXXXX").string();
      const int fd = mkstemp(t.data());
      if (fd < 0) return false;
      s.tmp = std::move(t);
      s.file = fdopen(fd, "wb");
      if (!s.file) { close(fd); return false; }
    }
    return (bytes.empty() || fwrite(bytes.data(), 1, bytes.size(), s.file) == bytes.size()) &&
           (stream || s.finish());
  }
  int publish() {
    for (auto& [_, s] : slots) if (!s.finish()) return 1;
    // An exchange keeps the previous file in the slot until the batch commits.
    std::vector<Slot*> published;
    for (auto& [_, s] : slots) if (!s.tmp.empty()) {
      if (renamex_np(s.tmp.c_str(), s.path.c_str(), s.fresh ? RENAME_EXCL : RENAME_SWAP)) {
        for (auto it = published.rbegin(); it != published.rend(); ++it) {
          auto& prev = **it;
          if (prev.fresh) {
            if (unlink(prev.path.c_str())) failMsg("cannot undo output " + prev.path.string());
          } else if (renamex_np(prev.tmp.c_str(), prev.path.c_str(), RENAME_SWAP)) {
            failMsg("cannot restore " + prev.path.string() + ", original retained at " + prev.tmp);
            prev.tmp.clear();
          }
        }
        return 1;
      }
      if (s.fresh) s.tmp.clear();
      published.push_back(&s);
    }
    return 0;
  }
};

void printUsage(const char* prog) {
  std::cerr << "Usage: " << prog
            << " --plan FILE --expect-plan HEX [--expect-requests HEX] [--expect-build HEX]\n"
            << "  [--extent NAME=VAL]... [--weight ID=FILE]... [--input ID=FILE]... [--output ID=FILE]...\n"
            << "  [--calls N | --count N --stream-in/--stream-out ID=FILE... | --batch-manifest FILE] [--prepare] [--quiet]\n"
            << "  " << prog << " --device-info\n";
}

using Files = std::vector<std::pair<std::string, fs::path>>;

struct OutputSlot {
  AllocIdx alloc_idx;
  fs::path path;
  std::vector<uint8_t> buf;
};

int run(int argc, char** argv) {
  if (argc < 2) { printUsage(argv[0]); return 2; }
  std::optional<fs::path> plan_path, manifest_path;
  std::optional<std::string_view> expected, expected_req, expected_build;
  std::vector<std::pair<std::string, int64_t>> cli_extents;
  Files cli_in, cli_wt, cli_out, cli_sin, cli_sout;
  const std::map<std::string_view, Files*> file_opts{
      {"--input", &cli_in}, {"--weight", &cli_wt}, {"--output", &cli_out},
      {"--stream-in", &cli_sin}, {"--stream-out", &cli_sout}};
  std::optional<uint64_t> stream_count;
  int calls = 1;
  bool has_calls = false, do_prepare = false, quiet = false, info_only = false;
  auto takeOpt = [&](auto& dst, int& idx) {
    if (dst || idx + 1 >= argc) return false;
    dst = argv[++idx];
    return true;
  };
  for (int i = 1; i < argc; ++i) {
    const std::string_view arg(argv[i]);
    if (arg == "--expect-plan" && takeOpt(expected, i)) {}
    else if (arg == "--expect-requests" && takeOpt(expected_req, i)) {}
    else if (arg == "--expect-build" && takeOpt(expected_build, i)) {}
    else if (arg == "--plan" && takeOpt(plan_path, i)) {}
    else if (arg == "--batch-manifest" && takeOpt(manifest_path, i)) {}
    else if (arg == "--extent" && i + 1 < argc) {
      const auto kv = splitEq(argv[++i]);
      int64_t v = 0;
      if (!kv || !parseInt(kv->second, v)) return usageErr("invalid --extent, expected NAME=VAL");
      cli_extents.emplace_back(std::string(kv->first), v);
    } else if (auto it = file_opts.find(arg); it != file_opts.end() && i + 1 < argc) {
      const auto kv = splitEq(argv[++i]);
      if (!kv) return usageErr("invalid " + std::string(arg) + ", expected ID=FILE");
      it->second->emplace_back(kv->first, kv->second);
    } else if (arg == "--count" && !stream_count && i + 1 < argc) {
      uint64_t n = 0;
      if (!parseInt(argv[++i], n) || !n) return usageErr("--count must be >= 1");
      stream_count = n;
    } else if (arg == "--calls" && !has_calls && i + 1 < argc) {
      if (!parseInt(argv[++i], calls) || calls < 1) return usageErr("--calls must be >= 1");
      has_calls = true;
    } else if (arg == "--prepare") do_prepare = true;
    else if (arg == "--quiet") quiet = true;
    else if (arg == "--device-info") info_only = true;
    else { printUsage(argv[0]); return usageErr("unknown or incomplete option '" + std::string(arg) + "'"); }
  }
  const bool stream_mode = !cli_sin.empty() || !cli_sout.empty() || stream_count.has_value();
  const bool manifest_mode = manifest_path.has_value();
  if (info_only) {
    if (argc != 2) return usageErr("inspection takes no execution options");
    auto dev = MetalSession::probe();
    if (!dev) return fatal(dev.error());
    printDeviceInfo(*dev);
    return 0;
  }
  if (stream_mode && manifest_mode) return usageErr("cannot combine --batch-manifest with --stream-in/--stream-out/--count");
  if ((stream_mode || manifest_mode) && has_calls) return usageErr("cannot combine --calls with stream or manifest mode");
  if (stream_mode && !stream_count) return usageErr("--stream-in/--stream-out requires --count N");
  if (stream_mode && cli_sin.empty() && cli_sout.empty()) return usageErr("--count requires at least one --stream-in or --stream-out");
  if (!plan_path || !expected) { printUsage(argv[0]); return usageErr("require --plan and trusted --expect-plan"); }
  if (!isHex64(*expected)) return usageErr("--expect-plan must be 64 lowercase non-zero hex characters");
  if (expected_req && !isHex64(*expected_req)) return usageErr("--expect-requests must be 64 lowercase non-zero hex characters");
  if (expected_build && !isHex64(*expected_build)) return usageErr("--expect-build must be 64 lowercase non-zero hex characters");

  auto vp = readPlan(*plan_path, *expected, expected_req.value_or(""), expected_build.value_or(""));
  if (!vp) return fatal(vp.error());
  Results results;
  if (!results.bind(*plan_path) || (manifest_path && !results.bind(*manifest_path))) return 1;
  for (const auto& a : vp->allocations())
    if (auto* t = std::get_if<SafetensorsSlice>(&a.backing); t && !results.bind(t->file)) return 1;

  auto bindOut = [&](const ValidatedPlan& p, std::string_view name, const fs::path& file,
                     std::vector<bool>& seen, std::string_view label, std::string_view pfx = {}) -> std::optional<AllocIdx> {
    const auto idx = p.findAlloc(name);
    if (!idx || p.allocations()[*idx].role != BufferRole::CallerOutput || seen[*idx] || !results.bind(file, true)) {
      failMsg(std::string(pfx) + "invalid or duplicate " + std::string(label) + " '" + std::string(name) + "'");
      return std::nullopt;
    }
    seen[*idx] = true;
    return idx;
  };
  std::vector<bool> out_bound(vp->allocations().size(), false);
  std::vector<OutputSlot> out_slots;
  for (const auto& [name, file] : cli_out) {
    auto idx = bindOut(*vp, name, file, out_bound, "--output");
    if (!idx) return 1;
    out_slots.push_back({*idx, file, {}});
  }
  auto finishOutputs = [&](const std::vector<bool>* mask = nullptr) {
    for (const auto& os : out_slots)
      if ((!mask || (*mask)[os.alloc_idx]) && !results.write(os.path, os.buf)) return 1;
    return results.publish();
  };
  if (vp->kernels().empty()) {
    if (auto dev = MetalSession::probe(vp->profile()); !dev) return fatal(dev.error());
    if (!cli_extents.empty() || !cli_in.empty() || !cli_wt.empty() || stream_mode || manifest_mode) return 1;
    if (finishOutputs()) return 1;
    std::cout << "empty result, no GPU submission\n";
    return 0;
  }
  for (const auto& a : vp->allocations()) {
    const auto* c = std::get_if<CallerSupplied>(&a.backing);
    if (c && c->typed_file)
      (a.role == BufferRole::ReadOnlyWeight ? cli_wt : cli_in).emplace_back(a.id, plan_path->parent_path() / (a.id + ".bin"));
  }
  auto sess_res = MetalSession::create(std::move(*vp));
  if (!sess_res) return fatal(sess_res.error());
  MetalSession sess = std::move(*sess_res);
  const auto& slots = sess.plan().allocations();
  printDeviceInfo(sess.deviceInfo());

  ExtentValues ext = ExtentValues::forPlan(sess.plan());
  for (const auto& [k, v] : cli_extents)
    if (!ext.setByName(sess.plan(), k, v)) return failMsg("fatal: unknown extent '" + k + "' for plan '" + sess.plan().name() + "'");
  for (const auto& s : slots)
    if (s.byte_size > sess.deviceInfo().max_buffer_length) return failMsg("storage exceeds device buffer length");

  std::vector<std::optional<std::vector<uint8_t>>> uploads(slots.size());
  auto loadPayload = [&](const std::string& id, const fs::path& path, BufferRole role,
                         std::vector<uint8_t>& out, std::string& err, bool reject_typed = false) -> std::optional<AllocIdx> {
    const auto idx = sess.plan().findAlloc(id);
    if (!idx || slots[*idx].role != role || !std::holds_alternative<CallerSupplied>(slots[*idx].backing) ||
        (reject_typed && std::get<CallerSupplied>(slots[*idx].backing).typed_file)) {
      err = "invalid or unexpected payload '" + id + "'";
      return std::nullopt;
    }
    if (!results.bind(path) || !readFileBytes(path, slots[*idx].byte_size, out, err)) return std::nullopt;
    if (!sess.plan().validPayload(*idx, out)) { err = "invalid indirect indices in backing " + id; return std::nullopt; }
    return idx;
  };
  for (const auto& [files, role] : {std::pair{&cli_wt, BufferRole::ReadOnlyWeight}, {&cli_in, BufferRole::CallerInput}}) {
    for (const auto& [id, path] : *files) {
      std::vector<uint8_t> bytes;
      std::string err = "missing payload or input aliases an output";
      auto idx = loadPayload(id, path, role, bytes, err);
      if (!idx || uploads[*idx]) return failMsg(idx ? "duplicate payload '" + id + "'" : err);
      uploads[*idx] = std::move(bytes);
    }
  }

  auto missingRequired = [&](bool need_wt, const std::vector<bool>& extra_in, std::string_view ctx) {
    for (AllocIdx i = 0; i < slots.size(); ++i) {
      const auto& a = slots[i];
      if (!std::holds_alternative<CallerSupplied>(a.backing) || !a.byte_size) continue;
      if ((a.role == BufferRole::ReadOnlyWeight && need_wt && !uploads[i]) ||
          (a.role == BufferRole::CallerInput && !uploads[i] && !extra_in[i])) {
        failMsg(std::string(ctx) + "missing payload for '" + a.id + "' (" + std::to_string(a.byte_size) + " B)");
        return true;
      }
    }
    return false;
  };
  size_t total_caller_outputs = 0;
  for (const auto& s : slots) if (s.role == BufferRole::CallerOutput) ++total_caller_outputs;
  auto prepare = [&] {
    if (!do_prepare) return true;
    auto m = sess.prepare();
    if (!m) failMsg("fatal: " + formatError(m.error()));
    else {
      printCallMetrics("prepare", *m);
      if (!quiet) std::cout << formatReceipt("prepare", sess.deviceInfo(), sess.plan(), *expected, *m, 0, total_caller_outputs, 0ULL, 0ULL);
    }
    return m.has_value();
  };
  auto pushDefaults = [&](CallInputs& ci, bool need_wt, const std::vector<bool>* skip_in) {
    for (AllocIdx i = 0; i < slots.size(); ++i) {
      if (!uploads[i]) continue;
      if (slots[i].role == BufferRole::CallerInput && (!skip_in || !(*skip_in)[i]))
        ci.caller_inputs.push_back({i, *uploads[i]});
      else if (need_wt && slots[i].role == BufferRole::ReadOnlyWeight)
        ci.initial_weights.push_back({i, *uploads[i]});
    }
  };
  auto bindBuf = [](std::vector<BufferDownload>& dst, AllocIdx idx, std::vector<uint8_t>& buf, size_t n) {
    buf.resize(n);
    dst.push_back({idx, buf});
  };
  BatchSummary summary;
  // Keep streaming memory bounded. No execution receipt precedes its output.
  std::unique_ptr<FILE, decltype(&fclose)> receipts(quiet ? nullptr : tmpfile(), fclose);
  if (!quiet && !receipts) return failMsg("cannot stage execution receipts");
  auto commit = [&](const std::vector<bool>* mask = nullptr) {
    if (receipts && fseek(receipts.get(), 0, SEEK_SET)) return failMsg("cannot rewind receipts");
    if (finishOutputs(mask)) return 1;
    if (receipts) {
      char buf[8192];
      while (size_t n = fread(buf, 1, sizeof buf, receipts.get()))
        std::cout.write(buf, static_cast<std::streamsize>(n));
      if (ferror(receipts.get()) || !std::cout) return failMsg("cannot deliver receipts");
    }
    return 0;
  };
  auto execOne = [&](const CallInputs& ci, const std::string& label) {
    const auto m = sess.execute(ci);
    if (!m) { failMsg("fatal: " + label + ": " + formatError(m.error())); return false; }
    summary.count += 1u;
    summary.total_gpu_ms += m->gpu_completed_ms;
    summary.total_allocs += m->allocations_made;
    summary.total_compiles += m->compilations_made;
    summary.total_weight_xfer += m->weight_bytes_transferred;
    summary.peak_phys_footprint = std::max(summary.peak_phys_footprint, m->phys_footprint_peak_bytes);
    if (!quiet) {
      std::vector<NamedBytes> in_bufs;
      in_bufs.reserve(ci.caller_inputs.size());
      for (const auto& u : ci.caller_inputs)
        in_bufs.push_back({slots[u.alloc_idx].id, u.data});
      const uint64_t inputs_hash = hashNamedBuffers(std::move(in_bufs));

      std::vector<NamedBytes> out_bufs;
      out_bufs.reserve(ci.caller_outputs.size());
      for (const auto& d : ci.caller_outputs)
        out_bufs.push_back({slots[d.alloc_idx].id, std::span<const uint8_t>(d.dst.data(), d.dst.size())});
      const uint64_t outputs_hash = hashNamedBuffers(std::move(out_bufs));

      printCallMetrics(label, *m);
      if (fputs(formatReceipt("execute", sess.deviceInfo(), sess.plan(), *expected, *m,
                              ci.caller_outputs.size(), total_caller_outputs, inputs_hash, outputs_hash).c_str(),
                receipts.get()) < 0) return false;
    }
    return true;
  };

  if (!manifest_mode) {
    const uint64_t count = stream_count.value_or(static_cast<uint64_t>(calls));
    struct StreamIn { AllocIdx idx; fs::path path; std::ifstream ifs; std::vector<uint8_t> buf; };
    std::vector<bool> streamed_in(slots.size(), false);
    std::vector<StreamIn> sins;
    for (const auto& [id, path] : cli_sin) {
      const auto idx = sess.plan().findAlloc(id);
      if (!idx || slots[*idx].role != BufferRole::CallerInput ||
          !std::holds_alternative<CallerSupplied>(slots[*idx].backing) ||
          uploads[*idx] || streamed_in[*idx] || !results.bind(path))
        return failMsg("unexpected or duplicate --stream-in '" + id + "'");
      const uint64_t item_bytes = slots[*idx].byte_size;
      if (item_bytes && count > std::numeric_limits<uint64_t>::max() / item_bytes)
        return failMsg("--count * byte_size overflow for --stream-in '" + id + "'");
      auto file = openPayload(path, count * item_bytes, "stream");
      if (!file) return failMsg(file.error());
      streamed_in[*idx] = true;
      StreamIn s{*idx, path, std::move(*file), std::vector<uint8_t>(item_bytes)};
      if (sess.plan().hasIndexLaw(*idx)) {
        for (uint64_t i = 0; i < count; ++i)
          if (!s.ifs.read(reinterpret_cast<char*>(s.buf.data()), static_cast<std::streamsize>(item_bytes)) ||
              !sess.plan().validPayload(*idx, s.buf))
            return failMsg("invalid indirect indices in stream");
        if (!s.ifs.seekg(0)) return 1;
      }
      sins.push_back(std::move(s));
    }
    if (missingRequired(true, streamed_in, "")) return 1;
    std::vector<OutputSlot> souts;
    for (const auto& [id, path] : cli_sout) {
      auto idx = bindOut(sess.plan(), id, path, out_bound, "--stream-out");
      if (!idx) return 1;
      souts.push_back({*idx, path, std::vector<uint8_t>(slots[*idx].byte_size)});
    }
    if (auto checked = resolvePlanDispatches(sess.plan(), ext); !checked) return failMsg(formatError(checked.error()));
    if (!prepare()) return 1;
    CallInputs ci{std::move(ext), {}, {}, {}};
    pushDefaults(ci, true, nullptr);
    for (auto& s : sins) ci.caller_inputs.push_back({s.idx, s.buf});
    for (auto& os : out_slots) bindBuf(ci.caller_outputs, os.alloc_idx, os.buf, slots[os.alloc_idx].byte_size);
    for (auto& s : souts) ci.caller_outputs.push_back({s.alloc_idx, s.buf});
    const auto t0 = Clock::now();
    for (uint64_t i = 0; i < count; ++i) {
      for (auto& s : sins)
        if (!s.buf.empty() && !s.ifs.read(reinterpret_cast<char*>(s.buf.data()), static_cast<std::streamsize>(s.buf.size())))
          return failMsg("failed reading item " + std::to_string(i + 1u) + " from stream '" + slots[s.idx].id + "'");
      if (!execOne(ci, "call " + std::to_string(i + 1u))) return 1;
      ci.initial_weights.clear();
      for (const auto& s : souts) if (!results.write(s.path, s.buf, true)) return 1;
    }
    summary.total_wall_ms = elapsedMs(t0);
    if (commit()) return 1;
    if (stream_mode) printBatchSummary(summary);
    return 0;
  }

  // Batch manifest mode: validate all rows up front before allocating/compiling.
  if (missingRequired(true, std::vector<bool>(slots.size(), true), "")) return 1;
  std::ifstream mfs(*manifest_path);
  if (!mfs) return failMsg("cannot open batch manifest: " + manifest_path->string());
  struct ManifestItem {
    size_t line_no;
    std::vector<std::pair<AllocIdx, std::vector<uint8_t>>> inputs;
    std::vector<std::pair<AllocIdx, fs::path>> outputs;
    ExtentValues extents;
  };
  std::vector<ManifestItem> items;
  std::string line;
  for (size_t line_no = 1; std::getline(mfs, line); ++line_no) {
    if (!line.empty() && line.back() == '\r') line.pop_back();
    std::string_view sv(line);
    while (!sv.empty() && (sv.front() == ' ' || sv.front() == '\t')) sv.remove_prefix(1);
    if (sv.empty() || sv.front() == '#') continue;
    ManifestItem item{line_no, {}, {}, ext};
    std::vector<bool> seen_in(slots.size(), false), seen_out(slots.size(), false), seen_ext(sess.plan().extentNames().size(), false);
    const std::string pfx = "batch manifest line " + std::to_string(line_no) + ": ";
    for (size_t pos = 0; pos <= line.size();) {
      const size_t tab = line.find('\t', pos);
      const std::string_view tok = tab == std::string::npos ? std::string_view(line).substr(pos) : std::string_view(line).substr(pos, tab - pos);
      pos = tab == std::string::npos ? line.size() + 1u : tab + 1u;
      const auto colon = tok.find(':');
      const auto key = tok.substr(0, colon);
      const auto kv = colon == std::string_view::npos ? std::nullopt : splitEq(tok.substr(colon + 1u));
      if (tok.empty() || !kv) return failMsg(pfx + "invalid column '" + std::string(tok) + "'");
      if (key == "in") {
        std::vector<uint8_t> bytes;
        std::string err = "input aliases an output";
        auto idx = loadPayload(std::string(kv->first), kv->second, BufferRole::CallerInput, bytes, err, true);
        if (!idx || seen_in[*idx]) return failMsg(pfx + (idx ? "duplicate input" : err));
        seen_in[*idx] = true;
        item.inputs.emplace_back(*idx, std::move(bytes));
      } else if (key == "out") {
        fs::path out_path(kv->second);
        auto idx = bindOut(sess.plan(), kv->first, out_path, seen_out, "output", pfx);
        if (!idx) return 1;
        item.outputs.emplace_back(*idx, std::move(out_path));
      } else if (key == "ext") {
        auto eidx = sess.plan().findExtent(kv->first);
        int64_t v = 0;
        if (!eidx || seen_ext[*eidx] || !parseInt(kv->second, v))
          return failMsg(pfx + "invalid or duplicate extent '" + std::string(kv->first) + "'");
        seen_ext[*eidx] = true;
        item.extents.values[*eidx] = v;
      } else return failMsg(pfx + "unrecognized column '" + std::string(tok) + "'");
    }
    if (missingRequired(false, seen_in, pfx)) return 1;
    if (auto d = resolvePlanDispatches(sess.plan(), item.extents); !d) return failMsg(pfx + formatError(d.error()));
    items.push_back(std::move(item));
  }
  if (mfs.bad() || items.empty()) return failMsg("batch manifest contains no entries: " + manifest_path->string());
  if (!prepare()) return 1;

  std::vector<std::vector<uint8_t>> item_out(slots.size());
  std::vector<bool> ov_in(slots.size(), false), ov_out(slots.size(), false), used_def(slots.size(), false);
  const auto t0 = Clock::now();
  for (size_t i = 0; i < items.size(); ++i) {
    const auto& mi = items[i];
    CallInputs ci{mi.extents, {}, {}, {}};
    std::fill(ov_in.begin(), ov_in.end(), false);
    for (const auto& [idx, bytes] : mi.inputs) { ci.caller_inputs.push_back({idx, bytes}); ov_in[idx] = true; }
    pushDefaults(ci, i == 0u, &ov_in);
    std::fill(ov_out.begin(), ov_out.end(), false);
    for (const auto& [idx, _] : mi.outputs) {
      ov_out[idx] = true;
      bindBuf(ci.caller_outputs, idx, item_out[idx], slots[idx].byte_size);
    }
    for (auto& os : out_slots) if (!ov_out[os.alloc_idx]) {
      used_def[os.alloc_idx] = true;
      bindBuf(ci.caller_outputs, os.alloc_idx, os.buf, slots[os.alloc_idx].byte_size);
    }
    if (!execOne(ci, "call " + std::to_string(i + 1u))) return 1;
    for (const auto& [idx, path] : mi.outputs) if (!results.write(path, item_out[idx])) return 1;
  }
  if (commit(&used_def)) return 1;
  summary.total_wall_ms = elapsedMs(t0);
  printBatchSummary(summary);
  return 0;
}

}  // namespace

extern "C" int idris_ml_run(int argc, char** argv) {
  @autoreleasepool { return run(argc, argv); }
}
