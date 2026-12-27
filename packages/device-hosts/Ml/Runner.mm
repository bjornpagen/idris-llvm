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
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <sys/stat.h>
#include <utility>
#include <unistd.h>
#include <vector>

namespace {

using namespace idris::ml;
using Clock = std::chrono::steady_clock;

struct BatchSummary {
  uint64_t count = 0;
  double total_gpu_ms = 0.0;
  double total_wall_ms = 0.0;
  uint64_t total_allocs = 0;
  uint64_t total_compiles = 0;
  uint64_t total_weight_xfer = 0;
  uint64_t peak_phys_footprint = 0;
};

double toMiB(uint64_t bytes) {
  return static_cast<double>(bytes) / (1024.0 * 1024.0);
}

void printDeviceInfo(const DeviceInfo& d) {
  std::cout << "[device] name=\"" << d.name << "\""
            << " target=" << (d.target ? d.target : "unsupported")
            << " model=" << d.model << " macOS=" << d.os_build << " sdk=" << d.sdk
            << " registry_id=0x" << std::hex << d.registry_id << std::dec
            << " unified=" << (d.has_unified_memory ? "true" : "false")
            << " working_set=" << std::fixed << std::setprecision(1)
            << toMiB(d.recommended_max_working_set_bytes) << " MiB"
            << " max_buf=" << toMiB(d.max_buffer_length) << " MiB"
            << " max_tg_mem=" << d.max_threadgroup_memory_length << " B"
            << " families=[Apple7:" << (d.supports_apple7 ? 1 : 0)
            << ",Apple8:" << (d.supports_apple8 ? 1 : 0)
            << ",Apple9:" << (d.supports_apple9 ? 1 : 0)
            << ",Apple10:" << (d.supports_apple10 ? 1 : 0)
            << ",Apple11:" << d.supports_apple11
            << ",Metal3:" << (d.supports_metal3 ? 1 : 0)
            << ",Metal4:" << (d.supports_metal4 ? 1 : 0) << "]\n";
}

void printCallMetrics(std::string_view label, const CallMetrics& m) {
  std::cout << "[" << label << "]"
            << " allocs=" << m.allocations_made
            << " bytes_alloc=" << m.bytes_allocated
            << " compiles=" << m.compilations_made
            << " weight_xfer=" << m.weight_bytes_transferred
            << " h2d=" << m.host_to_device_bytes
            << " d2h=" << m.device_to_host_bytes
            << " cmdbufs=" << m.command_buffers_submitted
            << " dispatches=" << m.kernel_dispatches
            << " skipped_empty=" << m.kernels_skipped_empty
            << " cpu_waits=" << m.cpu_waits
            << " compile_ms=" << std::fixed << std::setprecision(3)
            << m.compile_ms << " gpu_ms=" << m.gpu_completed_ms
            << " wall_ms=" << m.host_wall_ms
            << " phys_footprint=" << std::setprecision(2)
            << toMiB(m.phys_footprint_bytes) << " MiB"
            << " (peak=" << toMiB(m.phys_footprint_peak_bytes) << " MiB)\n";
}

void printBatchSummary(const BatchSummary& s) {
  const double denom = s.count > 0u ? static_cast<double>(s.count) : 1.0;
  std::cout << "[batch]"
            << " count=" << s.count
            << " total_gpu_ms=" << std::fixed << std::setprecision(3)
            << s.total_gpu_ms
            << " total_wall_ms=" << s.total_wall_ms
            << " avg_gpu_ms=" << (s.total_gpu_ms / denom)
            << " avg_wall_ms=" << (s.total_wall_ms / denom)
            << " total_allocs=" << s.total_allocs
            << " total_compiles=" << s.total_compiles
            << " total_weight_xfer=" << s.total_weight_xfer
            << " peak_phys_footprint=" << std::setprecision(2)
            << toMiB(s.peak_phys_footprint) << " MiB\n";
}

void accumulateBatch(BatchSummary& s, const CallMetrics& m) {
  s.count += 1u;
  s.total_gpu_ms += m.gpu_completed_ms;
  s.total_allocs += m.allocations_made;
  s.total_compiles += m.compilations_made;
  s.total_weight_xfer += m.weight_bytes_transferred;
  s.peak_phys_footprint =
      std::max(s.peak_phys_footprint, m.phys_footprint_peak_bytes);
}

std::optional<std::pair<std::string_view, std::string_view>> splitEq(
    std::string_view sv) {
  const size_t eq = sv.find('=');
  if (eq == std::string_view::npos || eq == 0u || eq + 1u >= sv.size()) {
    return std::nullopt;
  }
  return std::make_pair(sv.substr(0, eq), sv.substr(eq + 1u));
}

template<class Int> bool integer(std::string_view sv, Int& out) {
  if (sv.empty()) return false;
  const auto [end, ec] = std::from_chars(sv.data(), sv.data() + sv.size(), out);
  return ec == std::errc{} && end == sv.data() + sv.size();
}

std::expected<std::ifstream,std::string> openPayload(
    const std::filesystem::path& path, uint64_t expected, const char* kind) {
  std::ifstream ifs(path, std::ios::binary | std::ios::ate);
  if (!ifs) return std::unexpected("cannot open file: " + path.string());
  const std::streamoff sz = ifs.tellg();
  if (sz < 0 || static_cast<uint64_t>(sz) != expected)
    return std::unexpected("expected a " + std::to_string(expected) + "-byte " + kind + " at " + path.string());
  if (!ifs.seekg(0)) return std::unexpected("cannot seek: " + path.string());
  return ifs;
}

bool readFileBytes(const std::filesystem::path& path, uint64_t expected,
                   std::vector<uint8_t>& out, std::string& err) {
  auto file = openPayload(path,expected,"payload");
  if (!file) { err = file.error(); return false; }
  out.resize(expected);
  if (expected && !file->read(reinterpret_cast<char*>(out.data()),static_cast<std::streamsize>(expected))) {
    err = "failed reading bytes from: " + path.string();
    return false;
  }
  return true;
}

// No client path changes until every call and every write succeeded. Each
// result is published by one same-directory rename, including raw streams.
namespace fs = std::filesystem;
class Results {
  // realpath cannot identify equivalent spellings of a nonexistent leaf.
  // Ask the destination volume to compare them in a private sibling space.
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
  std::map<fs::path, Slot> slots;
  using Identity = std::pair<dev_t,ino_t>;
  std::map<Identity,bool> used;
  std::map<Identity,Namespace> missing;
 public:
  bool bind(const fs::path& p, bool out = false) {
    std::error_code ec;
    if (p.empty() || p.string().find('\0') != std::string::npos) return false;
    const auto key = fs::weakly_canonical(fs::absolute(p), ec);
    if (ec) return false;
    // Existing paths can be hard links. Only read/read identity is shareable.
    struct stat file{};
    if (!stat(key.c_str(), &file)) {
      const auto [it,fresh] = used.emplace(Identity{file.st_dev,file.st_ino},out);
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
          !missing[{parent.st_dev,parent.st_ino}].claim(key)) return false;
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
    for (auto& [_, s] : slots) if (!s.tmp.empty()) {
      if (renamex_np(s.tmp.c_str(), s.path.c_str(), s.fresh ? RENAME_EXCL : 0)) return 1;
      s.tmp.clear();
    }
    return 0;
  }
};

void printUsage(const char* prog) {
  std::cerr
      << "Usage:\n"
      << "  " << prog
      << " --plan FILE --expect-plan HEX [--expect-requests HEX] [--expect-build HEX]\n"
      << "     [--extent NAME=VAL]... [--weight ID=FILE]... [--input ID=FILE]... [--output ID=FILE]... [--calls N] [--prepare] [--quiet]\n"
      << "  " << prog
      << " --plan FILE --expect-plan HEX [--expect-requests HEX] [--expect-build HEX] --count N\n"
      << "     [--extent NAME=VAL]... [--weight ID=FILE]... [--input ID=FILE]... [--stream-in ID=FILE]... [--output ID=FILE]... [--stream-out ID=FILE]... [--prepare] [--quiet]\n"
      << "  " << prog
      << " --plan FILE --expect-plan HEX [--expect-requests HEX] [--expect-build HEX] --batch-manifest <manifest.tsv>\n"
      << "     [--extent NAME=VAL]... [--weight ID=FILE]... [--input ID=FILE]... [--output ID=FILE]... [--prepare] [--quiet]\n"
      << "  " << prog << " --device-info\n";
}

double elapsedMs(Clock::time_point t0) {
  return std::chrono::duration<double, std::milli>(Clock::now() - t0).count();
}

int usageErr(std::string_view msg) {
  std::cerr << "idris-ml-run: " << msg << "\n";
  return 2;
}

int failMsg(std::string_view msg) {
  std::cerr << "idris-ml-run: " << msg << "\n";
  return 1;
}

int fatal(const PlanError& e) {
  return failMsg("fatal: " + formatError(e));
}

int run(int argc, char** argv) {
  if (argc < 2) {
    printUsage(argv[0]);
    return 2;
  }

  std::optional<std::filesystem::path> plan_path;
  std::optional<std::string_view> expected, expected_requests, expected_build;
  std::optional<std::filesystem::path> batch_manifest_path;
  std::vector<std::pair<std::string, int64_t>> cli_extents;
  using Files = std::vector<std::pair<std::string, fs::path>>;
  Files cli_inputs, cli_weights, cli_outputs, cli_stream_inputs, cli_stream_outputs;
  const std::map<std::string_view,Files*> bindings{
      {"--input",&cli_inputs}, {"--weight",&cli_weights}, {"--output",&cli_outputs},
      {"--stream-in",&cli_stream_inputs}, {"--stream-out",&cli_stream_outputs}};
  std::optional<uint64_t> stream_count;
  int calls = 1;
  bool has_calls = false;
  bool do_prepare = false;
  bool quiet = false;
  bool device_info_only = false;

  const auto takeOpt = [&](auto& dst, int& idx) {
    if (dst || idx + 1 >= argc) return false;
    dst = argv[++idx];
    return true;
  };
  for (int i = 1; i < argc; ++i) {
    const std::string_view arg(argv[i]);
    if (arg == "--expect-plan" && takeOpt(expected, i)) {
    } else if (arg == "--expect-requests" && takeOpt(expected_requests, i)) {
    } else if (arg == "--expect-build" && takeOpt(expected_build, i)) {
    } else if (arg == "--plan" && takeOpt(plan_path, i)) {
    } else if (arg == "--batch-manifest" && takeOpt(batch_manifest_path, i)) {
    } else if (arg == "--extent" && i + 1 < argc) {
      const auto kv = splitEq(argv[++i]);
      if (!kv) return usageErr("invalid --extent, expected NAME=VAL");
      int64_t v = 0;
      if (!integer(kv->second, v)) return usageErr("invalid integer in --extent");
      cli_extents.emplace_back(std::string(kv->first), v);
    } else if (auto it = bindings.find(arg); it != bindings.end() && i + 1 < argc) {
      const auto kv = splitEq(argv[++i]);
      if (!kv) return usageErr("invalid " + std::string(arg) + ", expected ID=FILE");
      it->second->emplace_back(kv->first,kv->second);
    } else if (arg == "--count" && !stream_count && i + 1 < argc) {
      uint64_t n = 0;
      if (!integer(argv[++i], n) || !n) return usageErr("--count must be >= 1");
      stream_count = n;
    } else if (arg == "--calls" && !has_calls && i + 1 < argc) {
      if (!integer(argv[++i],calls) || calls < 1) return usageErr("--calls must be >= 1");
      has_calls = true;
    } else if (arg == "--prepare") {
      do_prepare = true;
    } else if (arg == "--quiet") {
      quiet = true;
    } else if (arg == "--device-info") {
      device_info_only = true;
    } else {
      std::cerr << "idris-ml-run: unknown or incomplete option '" << arg
                << "'\n";
      printUsage(argv[0]);
      return 2;
    }
  }

  const bool stream_mode = !cli_stream_inputs.empty() ||
                           !cli_stream_outputs.empty() ||
                           stream_count.has_value();
  const bool manifest_mode = batch_manifest_path.has_value();

  if (device_info_only && argc != 2) return usageErr("inspection takes no execution options");
  if (stream_mode && manifest_mode) return usageErr("cannot combine --batch-manifest with --stream-in/--stream-out/--count");
  if ((stream_mode || manifest_mode) && has_calls) return usageErr("cannot combine --calls with --stream-in/--stream-out/--count or --batch-manifest");
  if (stream_mode && !stream_count.has_value()) return usageErr("--stream-in/--stream-out requires --count N");
  if (stream_mode && cli_stream_inputs.empty() && cli_stream_outputs.empty()) return usageErr("--count requires at least one --stream-in or --stream-out");
  if (device_info_only) {
    auto device = MetalSession::probe();
    if (!device) return fatal(device.error());
    printDeviceInfo(*device);
    return 0;
  }

  if (!plan_path || !expected) {
    std::cerr << "idris-ml-run: require --plan and trusted --expect-plan\n";
    printUsage(argv[0]);
    return 2;
  }

  auto vp = readPlan(*plan_path, *expected,
                     expected_requests.value_or(""), expected_build.value_or(""));
  if (!vp) return fatal(vp.error());
  Results results;
  if (!results.bind(*plan_path) ||
      (batch_manifest_path && !results.bind(*batch_manifest_path))) return 1;
  for (const auto& a : vp->allocations())
    if (auto* t = std::get_if<SafetensorsSlice>(&a.backing); t && !results.bind(t->file)) return 1;
  const auto bindOut = [&](const ValidatedPlan& plan, std::string_view name, const fs::path& file,
                           std::vector<bool>& seen, std::string_view label, std::string_view pfx = {}) -> std::optional<AllocIdx> {
    const auto idx = plan.findAlloc(name);
    if (!idx || plan.allocations()[*idx].role != BufferRole::CallerOutput || seen[*idx] || !results.bind(file, true)) {
      std::cerr << "idris-ml-run: " << pfx << "invalid or duplicate " << label << " '" << name << "'\n";
      return std::nullopt;
    }
    seen[*idx] = true;
    return idx;
  };
  struct OutputSlot {
    AllocIdx alloc_idx;
    std::filesystem::path path;
    std::vector<uint8_t> buf;
  };
  std::vector<bool> output_bound(vp->allocations().size(), false);
  std::vector<OutputSlot> output_slots;
  for (const auto& [name, file] : cli_outputs) {
    const auto idx = bindOut(*vp, name, file, output_bound, "--output");
    if (!idx) return 1;
    output_slots.push_back({*idx, file, {}});
  }
  const auto publish = [&]() {
    for (const OutputSlot& os : output_slots) {
      if (!results.write(os.path, os.buf)) return 1;
    }
    return results.publish();
  };
  if (vp->kernels().empty()) {
    if (auto device = MetalSession::probe(vp->profile()); !device) return fatal(device.error());
    if (!cli_extents.empty() || !cli_inputs.empty() || !cli_weights.empty() || stream_mode || manifest_mode)
      return 1;
    if (publish() != 0) return 1;
    std::cout << "empty result, no GPU submission\n";
    return 0;
  }
  for (const auto& alloc : vp->allocations()) {
    const auto* caller = std::get_if<CallerSupplied>(&alloc.backing);
    if (!caller || !caller->typed_file) continue;
    auto& files = alloc.role == BufferRole::ReadOnlyWeight ? cli_weights : cli_inputs;
    files.emplace_back(alloc.id, plan_path->parent_path() / (alloc.id + ".bin"));
  }
  auto sess_res = MetalSession::create(std::move(*vp));
  if (!sess_res) return fatal(sess_res.error());
  MetalSession sess = std::move(*sess_res);
  printDeviceInfo(sess.deviceInfo());

  ExtentValues ext = ExtentValues::forPlan(sess.plan());
  for (const auto& [k, v] : cli_extents) {
    if (!ext.setByName(sess.plan(), k, v))
      return failMsg("fatal: unknown extent '" + k + "' for plan '" + sess.plan().name() + "'");
  }

  // Validate all host payloads before uploading any immutable weight.
  // A missing file must never silently turn into a tensor of zeros.
  const auto& slots = sess.plan().allocations();
  for (const auto& slot : slots)
    if (slot.byte_size > sess.deviceInfo().max_buffer_length)
      return failMsg("storage exceeds device buffer length");
  std::vector<std::optional<std::vector<uint8_t>>> uploads(slots.size());
  const auto loadPayload = [&](const std::string& id, const fs::path& path, BufferRole role,
                               std::vector<uint8_t>& out, std::string& err, bool reject_typed = false) {
    const auto idx = sess.plan().findAlloc(id);
    if (!idx || slots[*idx].role != role ||
        !std::holds_alternative<CallerSupplied>(slots[*idx].backing) ||
        (reject_typed && std::get<CallerSupplied>(slots[*idx].backing).typed_file)) {
      err = "invalid or unexpected payload '" + id + "'";
      return std::optional<AllocIdx>{};
    }
    if (!results.bind(path) || !readFileBytes(path, slots[*idx].byte_size, out, err)) return std::optional<AllocIdx>{};
    if (!sess.plan().validPayload(*idx, out)) {
      err = "invalid indirect indices in backing " + id;
      return std::optional<AllocIdx>{};
    }
    return idx;
  };
  const auto load = [&](const auto& files, BufferRole role) {
    for (const auto& [id, path] : files) {
      std::vector<uint8_t> bytes;
      std::string error = "missing payload or input aliases an output";
      auto idx = loadPayload(id, path, role, bytes, error);
      if (!idx || uploads[*idx]) {
        failMsg(idx ? "duplicate payload '" + id + "'" : error);
        return false;
      }
      uploads[*idx] = std::move(bytes);
    }
    return true;
  };
  if (!load(cli_weights, BufferRole::ReadOnlyWeight) ||
      !load(cli_inputs, BufferRole::CallerInput)) return 1;
  const auto prepare = [&] {
    if (!do_prepare) return true;
    auto m = sess.prepare();
    if (!m) std::cerr << "idris-ml-run: fatal: " << formatError(m.error()) << "\n";
    else printCallMetrics("prepare", *m);
    return m.has_value();
  };
  const auto missingRequired = [&](bool include_weights, const std::vector<bool>& extra_in,
                                   const std::string& ctx) {
    for (AllocIdx idx = 0; idx < slots.size(); ++idx) {
      const AllocSpec& a = slots[idx];
      if (!std::holds_alternative<CallerSupplied>(a.backing) || a.byte_size == 0u) continue;
      if (a.role == BufferRole::ReadOnlyWeight) {
        if (include_weights && !uploads[idx]) {
          std::cerr << "idris-ml-run: " << ctx << "expected one " << a.byte_size
                    << "-byte payload for '" << a.id << "'\n";
          return true;
        }
      } else if (a.role == BufferRole::CallerInput && !uploads[idx] && !extra_in[idx]) {
        std::cerr << "idris-ml-run: " << ctx << "missing input payload for '" << a.id << "'\n";
        return true;
      }
    }
    return false;
  };
  const auto executeOne = [&](const CallInputs& ci, const std::string& label, BatchSummary& summary) {
    const auto m = sess.execute(ci);
    if (!m) {
      std::cerr << "idris-ml-run: fatal: " << label << ": " << formatError(m.error()) << "\n";
      return false;
    }
    accumulateBatch(summary, *m);
    if (!quiet) printCallMetrics(label, *m);
    return true;
  };
  const auto pushDefaultUploads = [&](CallInputs& ci, bool include_weights,
                                      const std::vector<bool>* skip_in) {
    for (AllocIdx idx = 0; idx < slots.size(); ++idx) {
      if (!uploads[idx]) continue;
      if (slots[idx].role == BufferRole::CallerInput && (!skip_in || !(*skip_in)[idx])) {
        ci.caller_inputs.push_back(BufferUpload{idx, *uploads[idx]});
      } else if (include_weights && slots[idx].role == BufferRole::ReadOnlyWeight) {
        ci.initial_weights.push_back(BufferUpload{idx, *uploads[idx]});
      }
    }
  };

  // A fixed request is a stream whose input and output slots never rebind.
  if (!manifest_mode) {
    const auto count = stream_count.value_or(static_cast<uint64_t>(calls));
    struct StreamInSlot {
      AllocIdx alloc_idx = 0;
      fs::path path;
      std::ifstream ifs;
      std::vector<uint8_t> buf;
    };

    std::vector<bool> is_streamed_in(slots.size(), false);
    std::vector<StreamInSlot> stream_in_slots;
    stream_in_slots.reserve(cli_stream_inputs.size());
    for (const auto& [id, path] : cli_stream_inputs) {
      const auto idx = sess.plan().findAlloc(id);
      if (!idx || slots[*idx].role != BufferRole::CallerInput ||
          !std::holds_alternative<CallerSupplied>(slots[*idx].backing) ||
          uploads[*idx] || is_streamed_in[*idx] || !results.bind(path))
        return failMsg("unexpected or duplicate --stream-in '" + id + "'");
      const uint64_t item_bytes = slots[*idx].byte_size;
      if (item_bytes > 0u && count > std::numeric_limits<uint64_t>::max() / item_bytes)
        return failMsg("--count * byte_size overflow for --stream-in '" + id + "'");
      auto file = openPayload(path, count * item_bytes, "stream");
      if (!file) return failMsg(file.error());
      is_streamed_in[*idx] = true;
      StreamInSlot slot{*idx, path, std::move(*file), std::vector<uint8_t>(item_bytes)};
      if (sess.plan().hasIndexLaw(*idx)) {
        for (uint64_t i = 0; i < count; ++i) {
          if (!slot.ifs.read(reinterpret_cast<char*>(slot.buf.data()),
                             static_cast<std::streamsize>(item_bytes)) ||
              !sess.plan().validPayload(*idx, slot.buf))
            return failMsg("invalid indirect indices in stream");
        }
        if (!slot.ifs.seekg(0)) return 1;
      }
      stream_in_slots.push_back(std::move(slot));
    }

    if (missingRequired(true, is_streamed_in, "")) return 1;

    std::vector<OutputSlot> stream_out_slots;
    stream_out_slots.reserve(cli_stream_outputs.size());
    for (const auto& [id, path] : cli_stream_outputs) {
      const auto idx = bindOut(sess.plan(), id, path, output_bound, "--stream-out");
      if (!idx) return 1;
      stream_out_slots.push_back({*idx, path, std::vector<uint8_t>(static_cast<size_t>(slots[*idx].byte_size))});
    }

    if (auto checked = resolvePlanDispatches(sess.plan(), ext); !checked) return failMsg(formatError(checked.error()));
    if (!prepare()) return 1;

    CallInputs ci;
    ci.extents = std::move(ext);
    pushDefaultUploads(ci, true, nullptr);
    for (StreamInSlot& s : stream_in_slots) ci.caller_inputs.push_back(BufferUpload{s.alloc_idx, s.buf});
    for (OutputSlot& os : output_slots) {
      os.buf.resize(static_cast<size_t>(slots[os.alloc_idx].byte_size));
      ci.caller_outputs.push_back(BufferDownload{os.alloc_idx, os.buf});
    }
    for (OutputSlot& s : stream_out_slots) ci.caller_outputs.push_back(BufferDownload{s.alloc_idx, s.buf});

    BatchSummary summary;
    const auto batch_t0 = Clock::now();
    for (uint64_t item = 0; item < count; ++item) {
      for (StreamInSlot& s : stream_in_slots) {
        if (!s.buf.empty() && !s.ifs.read(reinterpret_cast<char*>(s.buf.data()),
                                          static_cast<std::streamsize>(s.buf.size())))
          return failMsg("failed reading item " + std::to_string(item + 1u) +
                         " from stream input '" + slots[s.alloc_idx].id + "' (" + s.path.string() + ")");
      }
      if (!executeOne(ci, "call " + std::to_string(item + 1u), summary)) return 1;
      ci.initial_weights.clear();
      for (const auto& s : stream_out_slots)
        if (!results.write(s.path, s.buf, true)) return 1;
    }
    summary.total_wall_ms = elapsedMs(batch_t0);
    if (publish() != 0) return 1;
    if (stream_mode) printBatchSummary(summary);
    return 0;
  }

  struct ManifestItem {
    size_t line_no = 0;
    std::vector<std::pair<AllocIdx, std::vector<uint8_t>>> inputs;
    std::vector<std::pair<AllocIdx, fs::path>> outputs;
    ExtentValues extents;
  };
  if (missingRequired(true, std::vector<bool>(slots.size(), true), "")) return 1;
  std::ifstream mfs(*batch_manifest_path);
  if (!mfs) return failMsg("cannot open batch manifest: " + batch_manifest_path->string());

  std::vector<ManifestItem> items;
  std::string raw_line;
  size_t line_no = 0;
  while (std::getline(mfs, raw_line)) {
    ++line_no;
    if (!raw_line.empty() && raw_line.back() == '\r') raw_line.pop_back();
    std::string_view check_ws(raw_line);
    while (!check_ws.empty() && (check_ws.front() == ' ' || check_ws.front() == '\t')) check_ws.remove_prefix(1);
    if (check_ws.empty() || check_ws.front() == '#') continue;

    ManifestItem item{line_no, {}, {}, ext};
    std::vector<bool> seen_in(slots.size(), false), seen_out(slots.size(), false);
    std::vector<bool> seen_ext(sess.plan().extentNames().size(), false);
    const std::string pfx = "batch manifest line " + std::to_string(line_no) + ": ";
    size_t pos = 0;
    const std::string_view line_sv(raw_line);
    while (pos <= line_sv.size()) {
      const size_t tab = line_sv.find('\t', pos);
      const std::string_view tok = tab == std::string_view::npos ? line_sv.substr(pos) : line_sv.substr(pos, tab - pos);
      pos = (tab == std::string_view::npos) ? (line_sv.size() + 1u) : (tab + 1u);
      const auto colon = tok.find(':');
      const auto key = tok.substr(0, colon);
      const auto kv = colon == std::string_view::npos ? std::nullopt : splitEq(tok.substr(colon + 1));
      if (tok.empty() || !kv) return failMsg(pfx + "invalid column '" + std::string(tok) + "'");
      if (key == "in") {
        std::vector<uint8_t> bytes;
        std::string err = "input aliases an output";
        auto idx = loadPayload(std::string(kv->first), kv->second, BufferRole::CallerInput, bytes, err, true);
        if (!idx || seen_in[*idx]) return failMsg(pfx + (idx ? "duplicate input" : err));
        seen_in[*idx] = true;
        item.inputs.emplace_back(*idx, std::move(bytes));
      } else if (key == "out") {
        const fs::path out_path(kv->second);
        const auto idx = bindOut(sess.plan(), kv->first, out_path, seen_out, "output", pfx);
        if (!idx) return 1;
        item.outputs.emplace_back(*idx, out_path);
      } else if (key == "ext") {
        const auto eidx = sess.plan().findExtent(kv->first);
        int64_t v = 0;
        if (!eidx || seen_ext[*eidx] || !integer(kv->second, v))
          return failMsg(pfx + "invalid or duplicate extent '" + std::string(kv->first) + "'");
        seen_ext[*eidx] = true;
        item.extents.values[*eidx] = v;
      } else return failMsg(pfx + "unrecognized column '" + std::string(tok) + "'");
    }
    if (missingRequired(false, seen_in, pfx)) return 1;
    if (auto dispatch = resolvePlanDispatches(sess.plan(), item.extents); !dispatch)
      return failMsg(pfx + formatError(dispatch.error()));
    items.push_back(std::move(item));
  }
  if (mfs.bad() || items.empty())
    return failMsg("batch manifest contains no entries: " + batch_manifest_path->string());
  if (!prepare()) return 1;

  std::vector<std::vector<uint8_t>> item_out_bufs(slots.size());
  for (const ManifestItem& mi : items)
    for (const auto& [idx, _] : mi.outputs)
      if (item_out_bufs[idx].empty() && slots[idx].byte_size > 0u)
        item_out_bufs[idx].resize(static_cast<size_t>(slots[idx].byte_size));
  std::vector<bool> overridden_in(slots.size(), false), overridden_out(slots.size(), false), used_default(slots.size(), false);
  BatchSummary summary;
  const auto batch_t0 = Clock::now();
  for (size_t i = 0; i < items.size(); ++i) {
    const ManifestItem& mi = items[i];
    CallInputs ci;
    ci.extents = mi.extents;
    std::fill(overridden_in.begin(), overridden_in.end(), false);
    for (const auto& [idx, bytes] : mi.inputs) {
      ci.caller_inputs.push_back(BufferUpload{idx, bytes});
      overridden_in[idx] = true;
    }
    pushDefaultUploads(ci, i == 0u, &overridden_in);
    std::fill(overridden_out.begin(), overridden_out.end(), false);
    for (const auto& [idx, _] : mi.outputs) {
      overridden_out[idx] = true;
      ci.caller_outputs.push_back(BufferDownload{idx, item_out_bufs[idx]});
    }
    for (auto& os : output_slots) {
      if (!overridden_out[os.alloc_idx]) {
        used_default[os.alloc_idx] = true;
        os.buf.resize(slots[os.alloc_idx].byte_size);
        ci.caller_outputs.push_back(BufferDownload{os.alloc_idx, os.buf});
      }
    }
    if (!executeOne(ci, "call " + std::to_string(i + 1u) + " (manifest line " + std::to_string(mi.line_no) + ")", summary)) return 1;
    for (const auto& [idx, path] : mi.outputs)
      if (!results.write(path, item_out_bufs[idx])) return 1;
  }
  for (const auto& os : output_slots)
    if (used_default[os.alloc_idx] && !results.write(os.path, os.buf)) return 1;
  if (results.publish()) return 1;
  summary.total_wall_ms = elapsedMs(batch_t0);
  printBatchSummary(summary);
  return 0;

}

}  // namespace

extern "C" int idris_ml_run(int argc, char** argv) {
  @autoreleasepool {
    return run(argc, argv);
  }
}
