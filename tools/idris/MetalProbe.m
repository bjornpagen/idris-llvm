// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#include "../../packages/device-hosts/Ml/MetalAdmission.h"

static int diagnostic(const char *path, NSError *error) {
  fprintf(stderr, "%s: %s\n", path, error ? error.localizedDescription.UTF8String : "Metal lookup failed");
  return 1;
}

// Report the compiled library's compute pipelines, including macro-generated names.
int main(int argc, char **argv) {
  if (argc != 3) return 2;
  @autoreleasepool {
    id<MTLDevice> device = MTLCreateSystemDefaultDevice();
    if (!device) { fprintf(stderr, "No Metal device\n"); return 1; }
    const IdrisMetalFacts facts = idrisMetalFacts(device);
    if (!facts.target || strcmp(facts.target, argv[2])) return 2;
    MTLCompileOptions *options = idrisMetalOptions();
    if (!options) return 1;
    NSError *error = nil;
    NSString *source = [NSString stringWithContentsOfFile:@(argv[1])
                             encoding:NSUTF8StringEncoding error:&error];
    if (!source) return diagnostic(argv[1], error);
    id<MTLLibrary> library = [device newLibraryWithSource:source options:options error:&error];
    if (!library || error) return diagnostic(argv[1], error);
    for (NSString *name in library.functionNames) {
      id<MTLFunction> fn = [library newFunctionWithName:name];
      if (!fn) return diagnostic(argv[1], nil);
      if (fn.functionType != MTLFunctionTypeKernel) continue;
      id<MTLComputePipelineState> p = [device newComputePipelineStateWithFunction:fn error:&error];
      if (!p || error) return diagnostic(argv[1], error);
      printf("%s %lu %lu %lu %lu\n", name.UTF8String, p.threadExecutionWidth,
             p.maxTotalThreadsPerThreadgroup, p.staticThreadgroupMemoryLength, device.maxThreadgroupMemoryLength);
    }
    return 0;
  }
}
