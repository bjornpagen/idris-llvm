// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include "MetalAdmission.h"
#include <assert.h>
#include <math.h>
#include <stdio.h>

int main(int argc, char **argv) { @autoreleasepool {
  assert(argc == 2);
  id<MTLDevice> gpu = MTLCreateSystemDefaultDevice();
  id<MTLCommandQueue> queue = [gpu newCommandQueue];
  NSString *src = [NSString stringWithContentsOfFile:@(argv[1]) encoding:NSUTF8StringEncoding error:NULL];
  MTLCompileOptions *opts = idrisMetalOptions();
  assert(opts != nil);
  NSError *err = nil;
  id<MTLLibrary> lib = [gpu newLibraryWithSource:src options:opts error:&err];
  if (!lib) { fprintf(stderr, "metal compile failed: %s\n", err.localizedDescription.UTF8String); }
  assert(gpu && lib && queue);
  IdrisMetalFacts facts = idrisMetalFacts(gpu);
  fprintf(stdout, "[gpu-views] device=\"%s\" target=%s model=%s macOS=%s sdk=%d registry_id=0x%llx\n",
          gpu.name.UTF8String, facts.target ? facts.target : "unlisted",
          facts.model, facts.os_build, facts.sdk, (unsigned long long)gpu.registryID);
  NSMutableSet *remaining = [NSMutableSet setWithArray:@[@"simple",@"pair",@"ordered",@"narrow",@"reverse",@"skip",@"wide",@"relu",@"clamp",@"ratios",@"empty"]];
  char label[16];
  while (remaining.count) {
    MTLSize groups, threads;
    assert(scanf("%15s %lu%lu%lu %lu%lu%lu", label, &groups.width, &groups.height, &groups.depth,
                 &threads.width, &threads.height, &threads.depth) == 7);
    NSString *name = @(label);
    assert([remaining containsObject:name]);
    [remaining removeObject:name];
    id<MTLFunction> fn = [lib newFunctionWithName:name];
    id<MTLComputePipelineState> p = [gpu newComputePipelineStateWithFunction:fn error:NULL];
    assert(p);
    BOOL act = [name isEqual:@"relu"] || [name isEqual:@"clamp"], wide = [name isEqual:@"wide"];
    BOOL skip = [name isEqual:@"skip"], order = [name isEqual:@"ordered"];
    BOOL ratios = [name isEqual:@"ratios"];
    int count = wide ? 33 : act || skip ? 2 : ratios || order || [name isEqual:@"pair"] || [name isEqual:@"narrow"] ? 4 : 1;
    float x[128], w[128], b[128], extra[128], want[128] = {};
    // Separate multiply rounds to 1, fused multiply-add produces -2^-46.
    for (int i=0; i<128; ++i) {
      x[i] = order || wide ? 1 : 1 + 0x1p-23f;
      w[i] = order || act ? 0 : wide ? (i < 33 ? 0x1p25f : -0x1p25f) : 1 - 0x1p-23f;
      b[i] = order ? 0 : wide ? 1 : [name isEqual:@"empty"] ? -0.0f : -1;
      extra[i] = 7;
      if (wide) want[i] = 1;
    }
    if (order) { w[0]=0x1p25f; w[8]=-w[0]; w[16]=1; want[0]=want[2]=1; }
    if (skip) want[1]=7;
    if (act) { x[0]=want[0]=NAN; x[1]=-1; }
    // Round to float first, then to bfloat. Direct bfloat rounds the first three differently.
    if (ratios) {
      x[0]=0x1.0102p0f; w[0]=0x1.0001fep0f; want[0]=1;
      x[1]=0x1.7ffffep-126f; w[1]=128; want[1]=0x1p-132f;
      x[2]=-0x1.000002p-126f; w[2]=256; want[2]=-0.0f;
      x[3]=0x1p-149f; w[3]=0x1p-148f; want[3]=0.5f;
    }
    id<MTLCommandBuffer> cb = [queue commandBuffer];
    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
    [enc setComputePipelineState:p];
    float *inputs[] = {x,w,b,extra};
    int n = act || ratios ? 2 : skip ? 4 : 3;
    for (int i=0; i<n; ++i) [enc setBytes:inputs[i] length:sizeof x atIndex:i];
    id<MTLBuffer> out = [gpu newBufferWithLength:sizeof want options:MTLResourceStorageModeShared];
    memset(out.contents, 0x55, sizeof want);
    [enc setBuffer:out offset:0 atIndex:n];
    [enc dispatchThreadgroups:groups threadsPerThreadgroup:threads];
    [enc endEncoding]; [cb commit]; [cb waitUntilCompleted];
    assert(cb.status == MTLCommandBufferStatusCompleted);
    assert(cb.GPUStartTime > 0.0 && cb.GPUEndTime > cb.GPUStartTime);
    float *got = out.contents;
    for (int i=0; i<count; ++i) assert(isnan(want[i]) ? isnan(got[i]) : !memcmp(got+i, want+i, sizeof(float)));
    assert(((uint32_t *)out.contents)[count] == 0x55555555u);
  }
  assert(scanf(" %c", label) == EOF);
}}
