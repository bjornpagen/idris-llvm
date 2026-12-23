// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#include "MetalSession.h"
#include "Plan.h"
#include "ArrayPlan.h"
#include <algorithm>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <utility>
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
            << " registry_id=0x" << std::hex << d.registry_id << std::dec
            << " unified=" << (d.has_unified_memory ? "true" : "false")
            << " working_set=" << std::fixed << std::setprecision(1)
            << toMiB(d.recommended_max_working_set_bytes) << " MiB"
            << " max_buf=" << toMiB(d.max_buffer_length) << " MiB"
            << " max_tg_mem=" << d.max_threadgroup_memory_length << " B"
            << " families=[Apple7:" << (d.supports_apple7 ? 1 : 0)
            << ",Apple8:" << (d.supports_apple8 ? 1 : 0)
            << ",Apple9:" << (d.supports_apple9 ? 1 : 0)
            << ",Metal3:" << (d.supports_metal3 ? 1 : 0) << "]\n";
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

bool parseI64Strict(std::string_view sv, int64_t& out) {
  if (sv.empty()) return false;
  int64_t v = 0;
  const auto [end, ec] = std::from_chars(sv.data(), sv.data() + sv.size(), v);
  if (ec != std::errc{} || end != sv.data() + sv.size()) return false;
  out = v;
  return true;
}

bool parseU64Positive(std::string_view sv, uint64_t& out) {
  if (sv.empty()) return false;
  uint64_t v = 0;
  const auto [end, ec] = std::from_chars(sv.data(), sv.data() + sv.size(), v);
  if (ec != std::errc{} || end != sv.data() + sv.size() || v < 1u) {
    return false;
  }
  out = v;
  return true;
}

bool readFileBytes(const std::filesystem::path& path, uint64_t expected,
                   std::vector<uint8_t>& out, std::string& err) {
  std::ifstream ifs(path, std::ios::binary | std::ios::ate);
  if (!ifs) {
    err = "cannot open file: " + path.string();
    return false;
  }
  const std::streamoff sz = ifs.tellg();
  if (sz < 0 || static_cast<uint64_t>(sz) != expected) {
    err = "expected a " + std::to_string(expected) + "-byte payload at " + path.string();
    return false;
  }
  ifs.seekg(0, std::ios::beg);
  out.resize(static_cast<size_t>(sz));
  if (sz > 0 && !ifs.read(reinterpret_cast<char*>(out.data()), sz)) {
    err = "failed reading bytes from: " + path.string();
    return false;
  }
  return true;
}

bool writeFileBytes(const std::filesystem::path& path,
                    std::span<const uint8_t> data, std::string& err) {
  std::ofstream ofs(path, std::ios::binary);
  if (!ofs) {
    err = "cannot open output file: " + path.string();
    return false;
  }
  if (!data.empty()) {
    ofs.write(reinterpret_cast<const char*>(data.data()),
              static_cast<std::streamsize>(data.size()));
    if (!ofs) {
      err = "failed writing bytes to: " + path.string();
      return false;
    }
  }
  ofs.close();
  if (!ofs) {
    err = "failed closing output file: " + path.string();
    return false;
  }
  return true;
}

void printUsage(const char* prog) {
  std::cerr
      << "Usage:\n"
      << "  " << prog << " --array <plan.json> --output SLOT=FILE [--output SLOT=FILE]... [--calls N] [--prepare]\n"
      << "  " << prog
      << " --plan <plan.tsv> [--extent NAME=VAL]... [--weight ID=FILE]...\n"
      << "     [--input ID=FILE]... [--output ID=FILE]... [--calls N] [--prepare] [--quiet]\n"
      << "  " << prog
      << " --plan <plan.tsv> --count N [--extent NAME=VAL]... [--weight ID=FILE]...\n"
      << "     [--input ID=FILE]... [--stream-in ID=FILE]... [--output ID=FILE]... [--stream-out ID=FILE]... [--prepare] [--quiet]\n"
      << "  " << prog
      << " --plan <plan.tsv> --batch-manifest <manifest.tsv> [--extent NAME=VAL]... [--weight ID=FILE]...\n"
      << "     [--input ID=FILE]... [--output ID=FILE]... [--prepare] [--quiet]\n"
      << "  " << prog << " --device-info\n"
      << "  " << prog << " --inspect-safetensors <shard.safetensors> <tensor_name>\n";
}

int run(int argc, char** argv) {
  if (argc < 2) {
    printUsage(argv[0]);
    return 2;
  }

  std::optional<std::filesystem::path> plan_path;
  std::optional<std::filesystem::path> array_path;
  std::optional<std::filesystem::path> batch_manifest_path;
  std::vector<std::pair<std::string, int64_t>> cli_extents;
  std::vector<std::pair<std::string, std::filesystem::path>> cli_inputs;
  std::vector<std::pair<std::string, std::filesystem::path>> cli_weights;
  std::vector<std::pair<std::string, std::filesystem::path>> cli_outputs;
  std::vector<std::pair<std::string, std::filesystem::path>> cli_stream_inputs;
  std::vector<std::pair<std::string, std::filesystem::path>> cli_stream_outputs;
  std::optional<uint64_t> stream_count;
  int calls = 1;
  bool has_calls = false;
  bool do_prepare = false;
  bool quiet = false;
  bool device_info_only = false;
  std::optional<std::pair<std::filesystem::path, std::string>> inspect_st;

  for (int i = 1; i < argc; ++i) {
    const std::string_view arg(argv[i]);
    if (arg == "--array" && !array_path && i + 1 < argc) {
      array_path = std::filesystem::path(argv[++i]);
    } else if (arg == "--plan" && !plan_path && i + 1 < argc) {
      plan_path = std::filesystem::path(argv[++i]);
    } else if (arg == "--batch-manifest" && !batch_manifest_path && i + 1 < argc) {
      batch_manifest_path = std::filesystem::path(argv[++i]);
    } else if (arg == "--extent" && i + 1 < argc) {
      const auto kv = splitEq(argv[++i]);
      if (!kv) {
        std::cerr << "idris-ml-run: invalid --extent, expected NAME=VAL\n";
        return 2;
      }
      int64_t v = 0;
      if (!parseI64Strict(kv->second, v)) {
        std::cerr << "idris-ml-run: invalid integer in --extent\n";
        return 2;
      }
      cli_extents.emplace_back(std::string(kv->first), v);
    } else if (arg == "--input" && i + 1 < argc) {
      const auto kv = splitEq(argv[++i]);
      if (!kv) {
        std::cerr << "idris-ml-run: invalid --input, expected ID=FILE\n";
        return 2;
      }
      cli_inputs.emplace_back(std::string(kv->first),
                              std::filesystem::path(kv->second));
    } else if (arg == "--stream-in" && i + 1 < argc) {
      const auto kv = splitEq(argv[++i]);
      if (!kv) {
        std::cerr << "idris-ml-run: invalid --stream-in, expected ID=FILE\n";
        return 2;
      }
      cli_stream_inputs.emplace_back(std::string(kv->first),
                                     std::filesystem::path(kv->second));
    } else if (arg == "--weight" && i + 1 < argc) {
      const auto kv = splitEq(argv[++i]);
      if (!kv) {
        std::cerr << "idris-ml-run: invalid --weight, expected ID=FILE\n";
        return 2;
      }
      cli_weights.emplace_back(std::string(kv->first),
                               std::filesystem::path(kv->second));
    } else if (arg == "--output" && i + 1 < argc) {
      const auto kv = splitEq(argv[++i]);
      if (!kv) {
        std::cerr << "idris-ml-run: invalid --output, expected ID=FILE\n";
        return 2;
      }
      cli_outputs.emplace_back(std::string(kv->first),
                               std::filesystem::path(kv->second));
    } else if (arg == "--stream-out" && i + 1 < argc) {
      const auto kv = splitEq(argv[++i]);
      if (!kv) {
        std::cerr << "idris-ml-run: invalid --stream-out, expected ID=FILE\n";
        return 2;
      }
      cli_stream_outputs.emplace_back(std::string(kv->first),
                                      std::filesystem::path(kv->second));
    } else if (arg == "--count" && !stream_count && i + 1 < argc) {
      uint64_t n = 0;
      if (!parseU64Positive(argv[++i], n)) {
        std::cerr << "idris-ml-run: --count must be >= 1\n";
        return 2;
      }
      stream_count = n;
    } else if (arg == "--calls" && i + 1 < argc) {
      const std::string_view count(argv[++i]);
      const auto [end, ec] = std::from_chars(count.data(), count.data() + count.size(), calls);
      if (ec != std::errc{} || end != count.data() + count.size() || calls < 1) {
        std::cerr << "idris-ml-run: --calls must be >= 1\n";
        return 2;
      }
      has_calls = true;
    } else if (arg == "--prepare") {
      do_prepare = true;
    } else if (arg == "--quiet") {
      quiet = true;
    } else if (arg == "--device-info") {
      device_info_only = true;
    } else if (arg == "--inspect-safetensors" && i + 2 < argc) {
      const std::filesystem::path sp(argv[++i]);
      const std::string tn(argv[++i]);
      inspect_st = std::make_pair(sp, tn);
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

  if (array_path && (plan_path || inspect_st || device_info_only || !cli_extents.empty() ||
                     !cli_weights.empty() || !cli_inputs.empty() || cli_outputs.empty() ||
                     stream_mode || manifest_mode)) {
    std::cerr << "idris-ml-run: --array binds its inputs and extents and requires --output SLOT=FILE\n";
    return 2;
  }
  if (stream_mode && manifest_mode) {
    std::cerr << "idris-ml-run: cannot combine --batch-manifest with --stream-in/--stream-out/--count\n";
    return 2;
  }
  if ((stream_mode || manifest_mode) && has_calls) {
    std::cerr << "idris-ml-run: cannot combine --calls with --stream-in/--stream-out/--count or --batch-manifest\n";
    return 2;
  }
  if (stream_mode && !stream_count.has_value()) {
    std::cerr << "idris-ml-run: --stream-in/--stream-out requires --count N\n";
    return 2;
  }
  if (stream_mode && cli_stream_inputs.empty() && cli_stream_outputs.empty()) {
    std::cerr << "idris-ml-run: --count requires at least one --stream-in or --stream-out\n";
    return 2;
  }
  if (inspect_st) {
    const auto info =
        inspectSafetensorsTensor(inspect_st->first, inspect_st->second);
    if (!info) {
      std::cerr << "idris-ml-run: fatal: " << formatError(info.error()) << "\n";
      return 1;
    }
    std::cout << "tensor=" << info->tensor_name
              << "\tdtype=" << dtypeInfo(info->dtype).name << "\tshape=";
    for (size_t i = 0; i < info->shape.size(); ++i) {
      if (i > 0u) std::cout << 'x';
      std::cout << info->shape[i];
    }
    std::cout << "\tfile_offset=" << info->file_offset
              << "\tbytes=" << info->byte_length
              << "\tshard_bytes=" << info->file_size << "\n";
    return 0;
  }

  if (device_info_only) {
    ExecutionPlan empty;
    empty.name = "device_probe";
    auto vp = ValidatedPlan::finalize(std::move(empty));
    if (!vp) {
      std::cerr << "idris-ml-run: fatal: " << formatError(vp.error()) << "\n";
      return 1;
    }
    auto sess = MetalSession::create(std::move(*vp));
    if (!sess) {
      std::cerr << "idris-ml-run: fatal: " << formatError(sess.error()) << "\n";
      return 1;
    }
    printDeviceInfo(sess->deviceInfo());
    return 0;
  }

  if (!plan_path && !array_path) {
    std::cerr << "idris-ml-run: missing --array or --plan\n";
    printUsage(argv[0]);
    return 2;
  }

  auto vp = array_path ? array::read(*array_path) : parseExecutionPlanFile(*plan_path);
  if (!vp) {
    std::cerr << "idris-ml-run: fatal: " << formatError(vp.error()) << "\n";
    return 1;
  }
  struct OutputSlot {
    AllocIdx alloc_idx;
    std::filesystem::path path;
    std::vector<uint8_t> buf;
  };
  std::vector<OutputSlot> output_slots;
  for (const auto& [name, file] : cli_outputs) {
    const auto idx = vp->findAlloc(name);
    if (!idx || vp->allocations()[*idx].role != BufferRole::CallerOutput ||
        (array_path && std::ranges::any_of(output_slots, [&](const OutputSlot& s) {
          return s.alloc_idx == *idx || s.path.lexically_normal() == file.lexically_normal();
        }))) {
      std::cerr << "idris-ml-run: invalid or duplicate --output " << name << "\n";
      return 1;
    }
    output_slots.push_back({*idx, file, {}});
  }
  const auto publish = [&]() {
    for (const OutputSlot& os : output_slots) {
      std::string error;
      if (!writeFileBytes(os.path, os.buf, error)) {
        std::cerr << "idris-ml-run: " << error << "\n";
        return 1;
      }
    }
    return 0;
  };
  if (array_path) {
    // An empty artifact only publishes the manifest. No buffers, shader
    // or device are needed to deliver its zero-length results.
    if (vp->kernels().empty()) {
      std::cout << "empty result, no GPU submission\n";
      return publish();
    }
    for (const auto& alloc : vp->allocations()) {
      if (alloc.role == BufferRole::CallerOutput) continue;
      auto& files = alloc.role == BufferRole::ReadOnlyWeight ? cli_weights : cli_inputs;
      files.emplace_back(alloc.id, array_path->parent_path() / (alloc.id + ".bin"));
    }
  }
  auto sess_res = MetalSession::create(std::move(*vp));
  if (!sess_res) {
    std::cerr << "idris-ml-run: fatal: " << formatError(sess_res.error())
              << "\n";
    return 1;
  }
  MetalSession sess = std::move(*sess_res);
  printDeviceInfo(sess.deviceInfo());

  ExtentValues ext = ExtentValues::forPlan(sess.plan());
  for (const auto& [k, v] : cli_extents) {
    if (!ext.setByName(sess.plan(), k, v)) {
      std::cerr << "idris-ml-run: fatal: unknown extent '" << k
                << "' for plan '" << sess.plan().name() << "'\n";
      return 1;
    }
  }

  // Validate all host payloads before uploading any immutable weight.
  // A missing file must never silently turn into a tensor of zeros.
  const auto& slots = sess.plan().allocations();
  std::vector<std::optional<std::vector<uint8_t>>> uploads(slots.size());
  const auto load = [&](const auto& files, BufferRole role) {
    for (const auto& [id, path] : files) {
      const auto idx = sess.plan().findAlloc(id);
      if (!idx || slots[*idx].role != role || uploads[*idx] ||
          !std::holds_alternative<CallerSupplied>(slots[*idx].backing)) {
        std::cerr << "idris-ml-run: unexpected or duplicate payload '" << id << "'\n";
        return false;
      }
      auto& bytes = uploads[*idx].emplace();
      std::string error;
      if (!readFileBytes(path, slots[*idx].byte_size, bytes, error)) {
        std::cerr << "idris-ml-run: " << error << "\n";
        return false;
      }
    }
    return true;
  };
  if (!load(cli_weights, BufferRole::ReadOnlyWeight) ||
      !load(cli_inputs, BufferRole::CallerInput)) return 1;

  if (stream_mode) {
    const uint64_t count = *stream_count;
    struct StreamInSlot {
      AllocIdx alloc_idx = 0;
      std::filesystem::path path;
      std::ifstream ifs;
      std::vector<uint8_t> buf;
    };
    struct StreamOutSlot {
      AllocIdx alloc_idx = 0;
      std::filesystem::path path;
      std::ofstream ofs;
      std::vector<uint8_t> buf;
    };

    std::vector<bool> is_streamed_in(slots.size(), false);
    std::vector<StreamInSlot> stream_in_slots;
    stream_in_slots.reserve(cli_stream_inputs.size());
    for (const auto& [id, path] : cli_stream_inputs) {
      const auto idx = sess.plan().findAlloc(id);
      if (!idx || slots[*idx].role != BufferRole::CallerInput ||
          !std::holds_alternative<CallerSupplied>(slots[*idx].backing) ||
          uploads[*idx] || is_streamed_in[*idx]) {
        std::cerr << "idris-ml-run: unexpected or duplicate --stream-in '" << id << "'\n";
        return 1;
      }
      const uint64_t item_bytes = slots[*idx].byte_size;
      if (item_bytes > 0u &&
          count > std::numeric_limits<uint64_t>::max() / item_bytes) {
        std::cerr << "idris-ml-run: --count * byte_size overflow for --stream-in '"
                  << id << "'\n";
        return 1;
      }
      const uint64_t expected_total = count * item_bytes;
      std::ifstream ifs(path, std::ios::binary | std::ios::ate);
      if (!ifs) {
        std::cerr << "idris-ml-run: cannot open stream input file: "
                  << path.string() << "\n";
        return 1;
      }
      const std::streamoff sz = ifs.tellg();
      if (sz < 0 || static_cast<uint64_t>(sz) != expected_total) {
        std::cerr << "idris-ml-run: expected a " << expected_total
                  << "-byte stream (" << count << " x " << item_bytes
                  << "B) at " << path.string() << "\n";
        return 1;
      }
      ifs.seekg(0, std::ios::beg);
      if (!ifs) {
        std::cerr << "idris-ml-run: failed seeking stream input file: "
                  << path.string() << "\n";
        return 1;
      }
      is_streamed_in[*idx] = true;
      StreamInSlot slot;
      slot.alloc_idx = *idx;
      slot.path = path;
      slot.ifs = std::move(ifs);
      slot.buf.resize(static_cast<size_t>(item_bytes));
      stream_in_slots.push_back(std::move(slot));
    }

    for (AllocIdx idx = 0; idx < slots.size(); ++idx) {
      const AllocSpec& a = slots[idx];
      if (!std::holds_alternative<CallerSupplied>(a.backing)) continue;
      if (a.role != BufferRole::CallerInput && a.role != BufferRole::ReadOnlyWeight) continue;
      if (a.byte_size == 0u && !uploads[idx] && !is_streamed_in[idx]) continue;
      if (!uploads[idx] && !is_streamed_in[idx]) {
        std::cerr << "idris-ml-run: expected one " << a.byte_size
                  << "-byte payload or stream for '" << a.id << "'\n";
        return 1;
      }
    }

    std::vector<bool> output_bound(slots.size(), false);
    for (const OutputSlot& os : output_slots) {
      if (output_bound[os.alloc_idx]) {
        std::cerr << "idris-ml-run: duplicate --output for '"
                  << slots[os.alloc_idx].id << "'\n";
        return 1;
      }
      output_bound[os.alloc_idx] = true;
    }

    std::vector<StreamOutSlot> stream_out_slots;
    stream_out_slots.reserve(cli_stream_outputs.size());
    for (const auto& [id, path] : cli_stream_outputs) {
      const auto idx = sess.plan().findAlloc(id);
      const auto norm = path.lexically_normal();
      const bool dup_path =
          std::ranges::any_of(stream_out_slots, [&](const StreamOutSlot& s) {
            return s.path.lexically_normal() == norm;
          }) ||
          std::ranges::any_of(output_slots, [&](const OutputSlot& s) {
            return s.path.lexically_normal() == norm;
          }) ||
          std::ranges::any_of(stream_in_slots, [&](const StreamInSlot& s) {
            return s.path.lexically_normal() == norm;
          });
      if (!idx || slots[*idx].role != BufferRole::CallerOutput ||
          output_bound[*idx] || dup_path) {
        std::cerr << "idris-ml-run: invalid or duplicate --stream-out '" << id
                  << "'\n";
        return 1;
      }
      output_bound[*idx] = true;
      StreamOutSlot slot;
      slot.alloc_idx = *idx;
      slot.path = path;
      slot.buf.resize(static_cast<size_t>(slots[*idx].byte_size));
      stream_out_slots.push_back(std::move(slot));
    }

    if (do_prepare) {
      const auto pm = sess.prepare();
      if (!pm) {
        std::cerr << "idris-ml-run: fatal: " << formatError(pm.error()) << "\n";
        return 1;
      }
      printCallMetrics("prepare", *pm);
    }

    for (StreamOutSlot& s : stream_out_slots) {
      s.ofs.open(s.path, std::ios::binary | std::ios::trunc);
      if (!s.ofs) {
        std::cerr << "idris-ml-run: cannot open stream output file: "
                  << s.path.string() << "\n";
        return 1;
      }
    }

    CallInputs ci;
    ci.extents = std::move(ext);
    for (AllocIdx idx = 0; idx < slots.size(); ++idx) {
      if (!uploads[idx]) continue;
      auto& dest = slots[idx].role == BufferRole::CallerInput
                       ? ci.caller_inputs
                       : ci.initial_weights;
      dest.push_back(BufferUpload{idx, *uploads[idx]});
    }
    for (StreamInSlot& s : stream_in_slots) {
      ci.caller_inputs.push_back(BufferUpload{s.alloc_idx, s.buf});
    }
    for (OutputSlot& os : output_slots) {
      os.buf.resize(static_cast<size_t>(slots[os.alloc_idx].byte_size));
      ci.caller_outputs.push_back(BufferDownload{os.alloc_idx, os.buf});
    }
    for (StreamOutSlot& s : stream_out_slots) {
      ci.caller_outputs.push_back(BufferDownload{s.alloc_idx, s.buf});
    }

    BatchSummary summary;
    const auto batch_t0 = Clock::now();
    for (uint64_t item = 0; item < count; ++item) {
      for (StreamInSlot& s : stream_in_slots) {
        if (!s.buf.empty()) {
          s.ifs.read(reinterpret_cast<char*>(s.buf.data()),
                     static_cast<std::streamsize>(s.buf.size()));
          if (!s.ifs) {
            std::cerr << "idris-ml-run: failed reading item " << (item + 1u)
                      << " from stream input '" << slots[s.alloc_idx].id
                      << "' (" << s.path.string() << ")\n";
            return 1;
          }
        }
      }
      const auto m = sess.execute(ci);
      if (!m) {
        std::cerr << "idris-ml-run: fatal: call " << (item + 1u) << ": "
                  << formatError(m.error()) << "\n";
        return 1;
      }
      accumulateBatch(summary, *m);
      if (!quiet) {
        printCallMetrics("call " + std::to_string(item + 1u), *m);
      }
      ci.initial_weights.clear();
      for (StreamOutSlot& s : stream_out_slots) {
        if (!s.buf.empty()) {
          s.ofs.write(reinterpret_cast<const char*>(s.buf.data()),
                      static_cast<std::streamsize>(s.buf.size()));
          if (!s.ofs) {
            std::cerr << "idris-ml-run: failed writing item " << (item + 1u)
                      << " to stream output '" << slots[s.alloc_idx].id
                      << "' (" << s.path.string() << ")\n";
            return 1;
          }
        }
      }
    }
    for (StreamOutSlot& s : stream_out_slots) {
      s.ofs.close();
      if (!s.ofs) {
        std::cerr << "idris-ml-run: failed closing stream output file: "
                  << s.path.string() << "\n";
        return 1;
      }
    }
    summary.total_wall_ms =
        std::chrono::duration<double, std::milli>(Clock::now() - batch_t0)
            .count();
    if (publish() != 0) return 1;
    printBatchSummary(summary);
    return 0;
  }

  if (manifest_mode) {
    struct ManifestItem {
      size_t line_no = 0;
      std::vector<std::pair<AllocIdx, std::filesystem::path>> inputs;
      std::vector<std::pair<AllocIdx, std::filesystem::path>> outputs;
      std::vector<std::pair<ExtentIdx, int64_t>> extents;
    };

    for (size_t i = 0; i < output_slots.size(); ++i) {
      for (size_t j = i + 1u; j < output_slots.size(); ++j) {
        if (output_slots[i].alloc_idx == output_slots[j].alloc_idx ||
            output_slots[i].path.lexically_normal() ==
                output_slots[j].path.lexically_normal()) {
          std::cerr << "idris-ml-run: duplicate --output '"
                    << slots[output_slots[j].alloc_idx].id << "'\n";
          return 1;
        }
      }
    }
    for (AllocIdx idx = 0; idx < slots.size(); ++idx) {
      const AllocSpec& a = slots[idx];
      if (a.role == BufferRole::ReadOnlyWeight &&
          std::holds_alternative<CallerSupplied>(a.backing) &&
          a.byte_size > 0u && !uploads[idx]) {
        std::cerr << "idris-ml-run: expected one " << a.byte_size
                  << "-byte payload for '" << a.id << "'\n";
        return 1;
      }
    }

    std::ifstream mfs(*batch_manifest_path);
    if (!mfs) {
      std::cerr << "idris-ml-run: cannot open batch manifest: "
                << batch_manifest_path->string() << "\n";
      return 1;
    }

    std::vector<ManifestItem> items;
    std::string raw_line;
    size_t line_no = 0;
    while (std::getline(mfs, raw_line)) {
      ++line_no;
      if (!raw_line.empty() && raw_line.back() == '\r') {
        raw_line.pop_back();
      }
      std::string_view check_ws(raw_line);
      while (!check_ws.empty() &&
             (check_ws.front() == ' ' || check_ws.front() == '\t')) {
        check_ws.remove_prefix(1);
      }
      if (check_ws.empty() || check_ws.front() == '#') continue;

      ManifestItem item;
      item.line_no = line_no;
      std::vector<bool> seen_in(slots.size(), false);
      std::vector<bool> seen_out(slots.size(), false);
      std::vector<bool> seen_ext(sess.plan().extentNames().size(), false);

      size_t pos = 0;
      const std::string_view line_sv(raw_line);
      while (pos <= line_sv.size()) {
        const size_t tab = line_sv.find('\t', pos);
        const std::string_view tok =
            tab == std::string_view::npos
                ? line_sv.substr(pos)
                : line_sv.substr(pos, tab - pos);
        pos = (tab == std::string_view::npos) ? (line_sv.size() + 1u)
                                              : (tab + 1u);
        if (tok.empty()) {
          std::cerr << "idris-ml-run: batch manifest line " << line_no
                    << ": empty tab-separated column\n";
          return 1;
        }
        if (tok.starts_with("in:")) {
          const auto kv = splitEq(tok.substr(3u));
          if (!kv) {
            std::cerr << "idris-ml-run: batch manifest line " << line_no
                      << ": invalid column '" << tok
                      << "', expected in:<id>=<path>\n";
            return 1;
          }
          const auto idx = sess.plan().findAlloc(kv->first);
          if (!idx || slots[*idx].role != BufferRole::CallerInput ||
              !std::holds_alternative<CallerSupplied>(slots[*idx].backing) ||
              seen_in[*idx]) {
            std::cerr << "idris-ml-run: batch manifest line " << line_no
                      << ": invalid or duplicate input '" << kv->first << "'\n";
            return 1;
          }
          seen_in[*idx] = true;
          item.inputs.emplace_back(*idx, std::filesystem::path(kv->second));
        } else if (tok.starts_with("out:")) {
          const auto kv = splitEq(tok.substr(4u));
          if (!kv) {
            std::cerr << "idris-ml-run: batch manifest line " << line_no
                      << ": invalid column '" << tok
                      << "', expected out:<id>=<path>\n";
            return 1;
          }
          const auto idx = sess.plan().findAlloc(kv->first);
          const std::filesystem::path out_path(kv->second);
          const auto norm = out_path.lexically_normal();
          const bool dup_path = std::ranges::any_of(
              item.outputs, [&](const auto& p) {
                return p.second.lexically_normal() == norm;
              });
          if (!idx || slots[*idx].role != BufferRole::CallerOutput ||
              seen_out[*idx] || dup_path) {
            std::cerr << "idris-ml-run: batch manifest line " << line_no
                      << ": invalid or duplicate output '" << kv->first
                      << "'\n";
            return 1;
          }
          seen_out[*idx] = true;
          item.outputs.emplace_back(*idx, out_path);
        } else if (tok.starts_with("ext:")) {
          const auto kv = splitEq(tok.substr(4u));
          if (!kv) {
            std::cerr << "idris-ml-run: batch manifest line " << line_no
                      << ": invalid column '" << tok
                      << "', expected ext:<name>=<val>\n";
            return 1;
          }
          const auto eidx = sess.plan().findExtent(kv->first);
          int64_t v = 0;
          if (!eidx || seen_ext[*eidx] || !parseI64Strict(kv->second, v)) {
            std::cerr << "idris-ml-run: batch manifest line " << line_no
                      << ": invalid or duplicate extent '" << kv->first
                      << "'\n";
            return 1;
          }
          seen_ext[*eidx] = true;
          item.extents.emplace_back(*eidx, v);
        } else {
          std::cerr << "idris-ml-run: batch manifest line " << line_no
                    << ": unrecognized column '" << tok
                    << "', expected in:<id>=<path>, out:<id>=<path>, or ext:<name>=<val>\n";
          return 1;
        }
      }

      for (AllocIdx idx = 0; idx < slots.size(); ++idx) {
        const AllocSpec& a = slots[idx];
        if (a.role != BufferRole::CallerInput ||
            !std::holds_alternative<CallerSupplied>(a.backing) ||
            a.byte_size == 0u) {
          continue;
        }
        if (!uploads[idx] && !seen_in[idx]) {
          std::cerr << "idris-ml-run: batch manifest line " << line_no
                    << ": missing input payload for '" << a.id << "'\n";
          return 1;
        }
      }

      for (const OutputSlot& os : output_slots) {
        if (seen_out[os.alloc_idx]) continue;
        const auto norm = os.path.lexically_normal();
        const bool dup_path = std::ranges::any_of(
            item.outputs, [&](const auto& p) {
              return p.second.lexically_normal() == norm;
            });
        if (dup_path) {
          std::cerr << "idris-ml-run: batch manifest line " << line_no
                    << ": output path collides with --output for '"
                    << slots[os.alloc_idx].id << "'\n";
          return 1;
        }
      }

      items.push_back(std::move(item));
    }

    if (items.empty()) {
      std::cerr << "idris-ml-run: batch manifest contains no entries: "
                << batch_manifest_path->string() << "\n";
      return 1;
    }

    if (do_prepare) {
      const auto pm = sess.prepare();
      if (!pm) {
        std::cerr << "idris-ml-run: fatal: " << formatError(pm.error()) << "\n";
        return 1;
      }
      printCallMetrics("prepare", *pm);
    }

    std::vector<std::vector<uint8_t>> item_in_bufs(slots.size());
    std::vector<std::vector<uint8_t>> item_out_bufs(slots.size());
    for (const ManifestItem& mi : items) {
      for (const auto& [idx, _] : mi.inputs) {
        if (item_in_bufs[idx].empty() && slots[idx].byte_size > 0u) {
          item_in_bufs[idx].resize(static_cast<size_t>(slots[idx].byte_size));
        }
      }
      for (const auto& [idx, _] : mi.outputs) {
        if (item_out_bufs[idx].empty() && slots[idx].byte_size > 0u) {
          item_out_bufs[idx].resize(static_cast<size_t>(slots[idx].byte_size));
        }
      }
    }
    for (const OutputSlot& os : output_slots) {
      if (item_out_bufs[os.alloc_idx].empty() &&
          slots[os.alloc_idx].byte_size > 0u) {
        item_out_bufs[os.alloc_idx].resize(
            static_cast<size_t>(slots[os.alloc_idx].byte_size));
      }
    }

    std::vector<bool> overridden_in(slots.size(), false);
    std::vector<bool> overridden_out(slots.size(), false);
    std::vector<std::pair<AllocIdx, std::filesystem::path>> effective_outputs;
    BatchSummary summary;
    const auto batch_t0 = Clock::now();

    for (size_t i = 0; i < items.size(); ++i) {
      const ManifestItem& mi = items[i];
      CallInputs ci;
      ci.extents = ext;
      for (const auto& [eidx, v] : mi.extents) {
        ci.extents.values[eidx] = v;
      }
      if (i == 0u) {
        for (AllocIdx idx = 0; idx < slots.size(); ++idx) {
          if (uploads[idx] && slots[idx].role == BufferRole::ReadOnlyWeight) {
            ci.initial_weights.push_back(BufferUpload{idx, *uploads[idx]});
          }
        }
      }

      std::fill(overridden_in.begin(), overridden_in.end(), false);
      for (const auto& [idx, path] : mi.inputs) {
        std::string error;
        if (!readFileBytes(path, slots[idx].byte_size, item_in_bufs[idx], error)) {
          std::cerr << "idris-ml-run: batch manifest line " << mi.line_no
                    << ": " << error << "\n";
          return 1;
        }
        ci.caller_inputs.push_back(BufferUpload{idx, item_in_bufs[idx]});
        overridden_in[idx] = true;
      }
      for (AllocIdx idx = 0; idx < slots.size(); ++idx) {
        if (uploads[idx] && slots[idx].role == BufferRole::CallerInput &&
            !overridden_in[idx]) {
          ci.caller_inputs.push_back(BufferUpload{idx, *uploads[idx]});
        }
      }

      std::fill(overridden_out.begin(), overridden_out.end(), false);
      effective_outputs.clear();
      for (const auto& [idx, path] : mi.outputs) {
        overridden_out[idx] = true;
        effective_outputs.emplace_back(idx, path);
        ci.caller_outputs.push_back(BufferDownload{idx, item_out_bufs[idx]});
      }
      for (const OutputSlot& os : output_slots) {
        if (!overridden_out[os.alloc_idx]) {
          effective_outputs.emplace_back(os.alloc_idx, os.path);
          ci.caller_outputs.push_back(
              BufferDownload{os.alloc_idx, item_out_bufs[os.alloc_idx]});
        }
      }

      const auto m = sess.execute(ci);
      if (!m) {
        std::cerr << "idris-ml-run: fatal: call " << (i + 1u)
                  << " (manifest line " << mi.line_no << "): "
                  << formatError(m.error()) << "\n";
        return 1;
      }
      accumulateBatch(summary, *m);
      if (!quiet) {
        printCallMetrics("call " + std::to_string(i + 1u), *m);
      }

      for (const auto& [idx, path] : effective_outputs) {
        std::string error;
        if (!writeFileBytes(path, item_out_bufs[idx], error)) {
          std::cerr << "idris-ml-run: batch manifest line " << mi.line_no
                    << ": " << error << "\n";
          return 1;
        }
      }
    }

    summary.total_wall_ms =
        std::chrono::duration<double, std::milli>(Clock::now() - batch_t0)
            .count();
    printBatchSummary(summary);
    return 0;
  }

  CallInputs ci;
  ci.extents = std::move(ext);
  for (AllocIdx idx = 0; idx < slots.size(); ++idx) {
    const AllocSpec& a = slots[idx];
    if (!std::holds_alternative<CallerSupplied>(a.backing)) continue;
    if (a.role != BufferRole::CallerInput && a.role != BufferRole::ReadOnlyWeight) continue;
    if (a.byte_size == 0 && !uploads[idx]) continue;
    if (!uploads[idx]) {
      std::cerr << "idris-ml-run: expected one " << a.byte_size
                << "-byte payload for '" << a.id << "'\n";
      return 1;
    }
    if (array_path && !array::validIndices(sess.plan(), idx, *uploads[idx])) {
      std::cerr << "idris-ml-run: invalid indirect indices in backing " << a.id << "\n";
      return 1;
    }
    auto& dest = a.role == BufferRole::CallerInput ? ci.caller_inputs : ci.initial_weights;
    dest.push_back(BufferUpload{idx, *uploads[idx]});
  }

  if (do_prepare) {
    const auto pm = sess.prepare();
    if (!pm) {
      std::cerr << "idris-ml-run: fatal: " << formatError(pm.error()) << "\n";
      return 1;
    }
    printCallMetrics("prepare", *pm);
  }

  for (OutputSlot& os : output_slots) {
    os.buf.resize(slots[os.alloc_idx].byte_size);
    ci.caller_outputs.push_back(BufferDownload{os.alloc_idx, os.buf});
  }
  for (int c = 0; c < calls; ++c) {
    const auto m = sess.execute(ci);
    if (!m) {
      std::cerr << "idris-ml-run: fatal: call " << (c + 1) << ": "
                << formatError(m.error()) << "\n";
      return 1;
    }
    if (!quiet) {
      printCallMetrics("call " + std::to_string(c + 1), *m);
    }
    ci.initial_weights.clear();
  }

  return publish();
}

}  // namespace

extern "C" int idris_ml_run(int argc, char** argv) {
  @autoreleasepool {
    return run(argc, argv);
  }
}
