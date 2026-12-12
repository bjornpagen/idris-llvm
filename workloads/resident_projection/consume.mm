// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The source application emits complete backing stores. Bind each allocation
// once, including a tied transpose, and keep it alive through completion.
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <mach/mach.h>
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
#ifdef ARRAY_ENTRY
#include <memory>
#include "Shard.h"
#endif

using Clock = std::chrono::steady_clock;
using Samples = std::vector<double>;

static double elapsed(Clock::time_point start) {
  return std::chrono::duration<double, std::micro>(Clock::now() - start).count();
}

static uint64_t footprint() {
  task_vm_info_data_t info{};
  mach_msg_type_number_t count = TASK_VM_INFO_COUNT;
  if (task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&info, &count) != KERN_SUCCESS)
    return 0;
  return info.phys_footprint;
}

static void report(const char *name, Samples &us) {
  double first = us.front();
  std::sort(us.begin() + 1, us.end());
  size_t warm = us.size() - 1;
  printf(" %s_first_us=%.3f %s_p50_us=%.3f %s_p95_us=%.3f", name, first, name,
         us[(warm + 1) / 2], name, us[(warm * 95 + 99) / 100]);
}

#ifdef ARRAY_ENTRY
extern "C" void ARRAY_ENTRY(void **, int64_t begin, int64_t end);
#else
static MTLSize sizeOf(NSArray<NSNumber *> *a) {
  return MTLSizeMake(a[0].unsignedIntegerValue, a[1].unsignedIntegerValue, a[2].unsignedIntegerValue);
}
#endif

int main(int argc, char **argv) {
  @autoreleasepool {
    if (argc != 2 && argc != 3) return 2;
    const auto iterations = strtoul(argv[1], nullptr, 10);
    if (iterations < 2) return 2;
    const auto start = Clock::now();
    size_t complete = 0;
    auto fail = [&](NSString *reason) {
      fprintf(stderr, "completed=%zu/%lu error=%s\n", complete, iterations, reason.UTF8String);
      return 1;
    };
    NSError *error = nil;
    NSData *raw = [NSData dataWithContentsOfFile:@"plan.json"];
    if (!raw) return fail(@"missing plan.json");
    NSDictionary *plan = [NSJSONSerialization JSONObjectWithData:raw options:0 error:&error];
    if (!plan) return fail(error.localizedDescription);
    NSDictionary *op = plan[@"operation"];
    NSArray *bindings = op[@"bindings"];
    NSMutableDictionary *allocs = [NSMutableDictionary dictionary];
    // The CPU argument table borrows raw bytes through the last join and
    // result read. ARC must retain the backing allocations for this scope.
    __attribute__((objc_precise_lifetime)) NSMutableArray<NSMutableData *> *buffers =
        [NSMutableArray array];
    struct Output { NSUInteger slot, bytes; };
    std::vector<Output> results;
    NSUInteger resultBytes = 0, backingBytes = 0;
    for (NSDictionary *b in bindings) {
      const NSUInteger bytes = [b[@"backingBytes"] unsignedIntegerValue];
      const BOOL output = [b[@"role"] isEqual:@"output"];
      NSNumber *key = b[@"backingId"];
      NSMutableData *storage = output ? nil : allocs[key];
      if (!storage) {
        if (output) {
          results.push_back({buffers.count, bytes});
          resultBytes += bytes;
          storage = [NSMutableData dataWithLength:bytes];
        } else {
          NSString *file = [key.stringValue stringByAppendingString:@".bin"];
          storage = [NSMutableData dataWithContentsOfFile:file];
          if (!storage || storage.length != bytes) return fail(file);
          allocs[key] = storage;
        }
        backingBytes += bytes;
        // Even an unused pointer argument needs an address for binding.
        if (!bytes) storage.length = sizeof(float);
      }
      [buffers addObject:storage];
    }
    if (results.empty()) return fail(@"expected a fresh output");
    for (NSNumber *scalar in plan[@"args"]) {
      int64_t value = scalar.longLongValue;
      [buffers addObject:[NSMutableData dataWithBytes:&value length:sizeof(value)]];
    }
    Samples wall, gpu;
    wall.reserve(iterations);
    gpu.reserve(iterations);
#ifdef ARRAY_ENTRY
    if (![op[@"target"] isEqual:@"cpu"]) return fail(@"expected a CPU product");
    std::vector<void *> args;
    for (NSMutableData *b in buffers) args.push_back(b.mutableBytes);
    const int64_t rows = [op[@"op"][@"m"] longLongValue];
    const int64_t span = argc == 3 ? strtoll(argv[2], nullptr, 10) : std::max<int64_t>(1, rows);
    IdrisRtRowPlan rowPlan{};
    if (!idris_rt_shard_prepare_rows(&rowPlan, rows, span, ARRAY_ENTRY))
      return fail(@"invalid CPU row plan");
    auto closePool = [](IdrisRtShardRuntime *rt) { idris_rt_shard_shutdown(rt, nullptr, nullptr); };
    std::unique_ptr<IdrisRtShardRuntime, decltype(closePool)> pool(idris_rt_shard_open(0, nullptr));
    if (!pool) return fail(@"cannot open CPU worker pool");
    printf("row_span=%lld ", span);
#else
    if (argc != 2) return fail(@"Metal uses the compiled launch grid");
    if (![op[@"target"] isEqual:@"metal"]) return fail(@"expected a Metal product");
    if ([plan[@"empty"] boolValue]) {
      if (resultBytes) return fail(@"empty grid has a nonempty result");
      printf("empty result, no GPU submission, backing_bytes=%lu\n", backingBytes);
      return 0;
    }
    id<MTLDevice> device = MTLCreateSystemDefaultDevice();
    if (!device) return fail(@"no Metal device");
    MTLCompileOptions *options = [MTLCompileOptions new];
    options.languageVersion = MTLLanguageVersion3_2;
    options.mathMode = MTLMathModeSafe;
    options.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
    NSString *source = [NSString stringWithContentsOfFile:@"kernel.metal" encoding:NSUTF8StringEncoding error:&error];
    if (!source) return fail(error.localizedDescription);
    id<MTLLibrary> lib = [device newLibraryWithSource:source options:options error:&error];
    if (!lib) return fail(error.localizedDescription);
    id<MTLFunction> fn = [lib newFunctionWithName:op[@"planName"]];
    if (!fn) return fail(@"missing kernel entry");
    id<MTLComputePipelineState> pipeline = [device newComputePipelineStateWithFunction:fn error:&error];
    if (!pipeline) return fail(error.localizedDescription);
    id<MTLCommandQueue> queue = [device newCommandQueue];
    if (!queue) return fail(@"cannot create command queue");
    MTLSize grid = sizeOf(plan[@"grid"]), block = sizeOf(plan[@"block"]), limit = device.maxThreadsPerThreadgroup;
    if (!grid.width || !grid.height || !grid.depth || !block.width || !block.height || !block.depth ||
        block.width > limit.width || block.height > limit.height || block.depth > limit.depth ||
        block.width * block.height * block.depth > pipeline.maxTotalThreadsPerThreadgroup ||
        pipeline.staticThreadgroupMemoryLength > device.maxThreadgroupMemoryLength)
      return fail(@"launch exceeds device or pipeline capabilities");
    NSMapTable *bound = [NSMapTable mapTableWithKeyOptions:NSPointerFunctionsObjectPointerPersonality
                                             valueOptions:NSPointerFunctionsStrongMemory];
    NSMutableArray<id<MTLBuffer>> *slots = [NSMutableArray array];
    for (NSMutableData *b in buffers) {
      id<MTLBuffer> buf = [bound objectForKey:b];
      if (!buf) {
        buf = [device newBufferWithBytes:b.bytes length:b.length options:MTLResourceStorageModeShared];
        if (!buf) return fail(@"Metal allocation failed");
        [bound setObject:buf forKey:b];
      }
      [slots addObject:buf];
    }
    printf("device=%s simd_width=%lu scratch_bytes=%lu ", device.name.UTF8String,
           pipeline.threadExecutionWidth, pipeline.staticThreadgroupMemoryLength);
#endif
    const double setup = elapsed(start);
    for (; complete < iterations; ++complete) @autoreleasepool {
      const auto submit = Clock::now();
#ifdef ARRAY_ENTRY
      if (!idris_rt_shard_run_rows(pool.get(), &rowPlan, args.data()))
        return fail(@"CPU row dispatch failed");
      wall.push_back(elapsed(submit));
#else
      id<MTLCommandBuffer> cb = [queue commandBuffer];
      id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
      if (!enc) return fail(@"cannot encode");
      [enc setComputePipelineState:pipeline];
      for (NSUInteger i = 0; i < slots.count; ++i) [enc setBuffer:slots[i] offset:0 atIndex:i];
      [enc dispatchThreadgroups:grid threadsPerThreadgroup:block];
      [enc endEncoding];
      [cb commit];
      [cb waitUntilCompleted];
      wall.push_back(elapsed(submit));
      if (cb.status != MTLCommandBufferStatusCompleted) return fail(cb.error.localizedDescription);
      gpu.push_back((cb.GPUEndTime - cb.GPUStartTime) * 1e6);
#endif
    }
    printf("completed=%zu/%lu setup_us=%.3f backing_bytes=%lu footprint_bytes=%llu outputs=%lu",
           complete, iterations, setup, backingBytes, footprint(), resultBytes / sizeof(float));
    for (auto [slot, bytes] : results) {
#ifdef ARRAY_ENTRY
      const float *values = static_cast<const float *>(args[slot]);
#else
      const float *values = static_cast<const float *>(slots[slot].contents);
#endif
      double sum = 0;
      for (NSUInteger i = 0; i < bytes / sizeof(float); ++i) sum += values[i];
      printf(" %s_sum=%.17g", [bindings[slot][@"slot"] UTF8String], sum);
    }
    report("host", wall);
    if (!gpu.empty()) report("gpu", gpu);
    puts("");
    return 0;
  }
}
