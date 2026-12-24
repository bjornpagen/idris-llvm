// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Resident Apple Metal host session: bind once, allocate once, compile once,
// submit batched dependency-graph command buffers, and account every transfer
// and physical footprint byte across repeated calls.
#ifndef IDRIS_ML_METAL_SESSION_H
#define IDRIS_ML_METAL_SESSION_H

#include "Plan.h"

#include <array>
#include <cstdint>
#include <expected>
#include <memory>
#include <span>
#include <string>
#include <vector>

namespace idris::ml {

struct DeviceInfo {
  std::string name;
  uint64_t registry_id = 0;
  uint64_t recommended_max_working_set_bytes = 0;
  uint64_t max_buffer_length = 0;
  uint64_t max_threadgroup_memory_length = 0;
  bool has_unified_memory = false;
  bool supports_apple7 = false;
  bool supports_apple8 = false;
  bool supports_apple9 = false;
  bool supports_apple10 = false;
  bool supports_metal3 = false;
  bool supports_metal4 = false;
};

// Strictly excludes runtime data (token IDs, routing histograms, step numbers,
// dynamic extent values).
struct ProgramCacheKey {
  std::string msl_sha256;
  std::string entry_name;
  std::string schedule_id;
  ArithContract arith_contract = ArithContract::StrictOrder;
  uint64_t registry_id;
  std::string shape_class;
  std::string view_layout_sig;
  std::string scalar_spec_sig;

  bool operator==(const ProgramCacheKey&) const = default;
};

struct PipelineInfo {
  std::string kernel_id;
  ProgramCacheKey cache_key;
  uint32_t max_total_threads_per_threadgroup = 0;
  uint32_t thread_execution_width = 0;
  uint64_t static_threadgroup_memory_length = 0;
  std::string compiler_warnings;
};

struct CallMetrics {
  uint64_t allocations_made = 0;
  uint64_t bytes_allocated = 0;
  uint64_t compilations_made = 0;
  uint64_t weight_bytes_transferred = 0;
  uint64_t host_to_device_bytes = 0;
  uint64_t device_to_host_bytes = 0;
  uint64_t command_buffers_submitted = 0;
  uint64_t kernel_dispatches = 0;
  uint64_t kernels_skipped_empty = 0;
  uint64_t cpu_waits = 0;
  double compile_ms = 0.0;
  double gpu_completed_ms = 0.0;
  double host_wall_ms = 0.0;
  uint64_t phys_footprint_bytes = 0;
  uint64_t phys_footprint_peak_bytes = 0;
};

struct PhysFootprintSample {
  uint64_t current_bytes = 0;
  uint64_t lifetime_peak_bytes = 0;
};

PhysFootprintSample sampleProcessPhysFootprint();

struct BufferUpload {
  AllocIdx alloc_idx = 0;
  std::span<const uint8_t> data;
};

struct BufferDownload {
  AllocIdx alloc_idx = 0;
  std::span<uint8_t> dst;
};

struct CallInputs {
  ExtentValues extents;
  std::vector<BufferUpload> caller_inputs;
  // Optional one-time initial payloads for ReadOnlyWeight(CallerSupplied)
  // allocations; refused if mutated after initialization.
  std::vector<BufferUpload> initial_weights;
  std::vector<BufferDownload> caller_outputs;
};

// Resident Metal execution session for one ValidatedPlan.
// Owns resident MTLBuffers (allocated once, shared across AliasOf views and
// DAG-disjoint scratch pools) and compiled pipeline cache (compiled once per
// unique ProgramCacheKey).
class MetalSession {
 public:
  static std::expected<DeviceInfo, PlanError> probe();
  static std::expected<MetalSession, PlanError> create(ValidatedPlan plan);

  ~MetalSession();
  MetalSession(MetalSession&&) noexcept;
  MetalSession& operator=(MetalSession&&) noexcept;
  MetalSession(const MetalSession&) = delete;
  MetalSession& operator=(const MetalSession&) = delete;

  const ValidatedPlan& plan() const;
  const DeviceInfo& deviceInfo() const;

  // Optional explicit warmup that allocates all resident buffers and compiles
  // all plan kernels before the first execute() call.
  std::expected<CallMetrics, PlanError> prepare();

  // Execute the plan once with runtime extents and caller I/O.
  // First call initializes any unallocated resident buffers and compiles any
  // uncached pipelines; subsequent calls reuse buffers and pipelines with zero
  // re-allocation, zero re-compilation, and zero weight re-transfer.
  std::expected<CallMetrics, PlanError> execute(const CallInputs& inputs);

  // Zero-copy shared-memory view of an allocation's resident bytes (valid after
  // first allocation / prepare()).
  std::expected<std::span<const uint8_t>, PlanError> readAllocationBytes(
      AllocIdx alloc_idx) const;

  // Opaque pointer identity of the underlying id<MTLBuffer> backing alloc_idx,
  // allowing tests to verify AliasOf tied weights share one Metal buffer.
  const void* nativeBufferIdentity(AllocIdx alloc_idx) const;

  uint64_t physicalBufferCount() const;
  uint64_t cachedPipelineCount() const;
  uint64_t totalAllocatedBytes() const;
  uint64_t allocatedBytesForRole(BufferRole role) const;
  std::optional<PipelineInfo> pipelineInfo(KernelIdx kernel_idx) const;

 private:
  struct Impl;
  explicit MetalSession(std::unique_ptr<Impl> impl);
  std::unique_ptr<Impl> impl_;
};

}  // namespace idris::ml

#endif  // IDRIS_ML_METAL_SESSION_H
