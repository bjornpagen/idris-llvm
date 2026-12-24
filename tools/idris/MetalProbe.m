// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <sys/sysctl.h>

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
    NSError *error = nil;
    NSString *source = [NSString stringWithContentsOfFile:@(argv[1])
                             encoding:NSUTF8StringEncoding error:&error];
    if (!source) return diagnostic(argv[1], error);
    MTLCompileOptions *options = [MTLCompileOptions new];
    char soc[128] = {0};
    size_t size = sizeof soc;
    BOOL m2 = !strcmp(argv[2], "metal-m2-max");
    if ((!m2 && strcmp(argv[2], "metal-m5-ultra")) || !device.registryID ||
        sysctlbyname("machdep.cpu.brand_string", soc, &size, NULL, 0) != 0 ||
        strcmp(soc, m2 ? "Apple M2 Max" : "Apple M5 Ultra")) return 2;
#ifdef __MAC_26_0
    if (@available(macOS 26.0, *)) {
      if (![device supportsFamily:MTLGPUFamilyMetal4] ||
          ![device supportsFamily:(m2 ? MTLGPUFamilyApple8 : MTLGPUFamilyApple10)]) return 2;
      options.languageVersion = MTLLanguageVersion4_0;
      options.mathMode = MTLMathModeSafe;
      options.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
    } else
#endif
    { fprintf(stderr, "Metal 4.0 unavailable\n"); return 1; }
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
