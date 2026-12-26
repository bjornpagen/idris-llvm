// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#ifndef IDRIS_ML_METAL_ADMISSION_H
#define IDRIS_ML_METAL_ADMISSION_H

#include <stdbool.h>
typedef struct {
  char model[32], os_build[32];
  int sdk, supports_apple11; // -1 when this SDK cannot ask.
  bool supports_apple7, supports_apple8, supports_apple9, supports_apple10;
  bool supports_metal3, supports_metal4;
  const char *target;
} IdrisMetalFacts;

#ifdef __OBJC__
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <TargetConditionals.h>
#include <string.h>
#include <sys/sysctl.h>

static inline MTLCompileOptions *idrisMetalOptions(void) {
#ifdef __MAC_26_0
  if (@available(macOS 26.0, *)) {
    MTLCompileOptions *opts = [MTLCompileOptions new];
    opts.languageVersion = MTLLanguageVersion4_0;
    opts.mathMode = MTLMathModeSafe;
    opts.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
    return opts;
  }
#endif
  return nil;
}

static inline bool idrisMetalString(const char *key, char *s, size_t size) {
  size_t n = size;
  return !sysctlbyname(key, s, &n, NULL, 0) && n > 1 && n <= size && s[n - 1] == 0;
}

// A family predicate is cumulative. Require a reviewed physical Mac and
// agreement between its SoC, selected GPU and most recent family.
static inline IdrisMetalFacts idrisMetalFacts(id<MTLDevice> dev) {
  IdrisMetalFacts f = {{0}, {0}, 0, -1, false, false, false, false, false, false, NULL};
#if TARGET_OS_OSX && !TARGET_OS_SIMULATOR && !TARGET_OS_MACCATALYST && defined(__arm64__)
  f.sdk = __MAC_OS_X_VERSION_MAX_ALLOWED;
  f.supports_apple7 = [dev supportsFamily:MTLGPUFamilyApple7];
  f.supports_apple8 = [dev supportsFamily:MTLGPUFamilyApple8];
  f.supports_apple9 = [dev supportsFamily:MTLGPUFamilyApple9];
  f.supports_metal3 = [dev supportsFamily:MTLGPUFamilyMetal3];
#ifdef __MAC_26_0
  if (@available(macOS 26.0, *)) {
#ifdef __MAC_27_0
    f.supports_apple11 = [dev supportsFamily:MTLGPUFamilyApple11];
#endif
    f.supports_apple10 = [dev supportsFamily:MTLGPUFamilyApple10];
    f.supports_metal4 = [dev supportsFamily:MTLGPUFamilyMetal4];
  }
#endif
  char soc[64];
  if (!idrisMetalString("hw.model", f.model, sizeof f.model) ||
      !idrisMetalString("kern.osversion", f.os_build, sizeof f.os_build) ||
      !idrisMetalString("machdep.cpu.brand_string", soc, sizeof soc) ||
      !dev.registryID || !dev.hasUnifiedMemory || !f.supports_metal4 ||
      ![dev.name isEqualToString:[NSString stringWithUTF8String:soc]]) return f;
  static const struct { const char *model, *chip; int family; } macs[] = {
    {"Mac14,5","Apple M2 Max",8}, {"Mac14,6","Apple M2 Max",8}, {"Mac14,13","Apple M2 Max",8},
    {"Mac17,2","Apple M5",10}, {"Mac17,3","Apple M5",10}, {"Mac17,4","Apple M5",10},
    {"Mac17,14","Apple M5 Max",10}, {"Mac17,15","Apple M5 Ultra",10}, {"Mac17,16","Apple M5 Pro",10},
    {"Mac18,1","Apple M6",11}, {"Mac18,5","Apple M6",11}
  };
  for (size_t i = 0; i < sizeof macs / sizeof *macs; ++i) {
    if (strcmp(f.model, macs[i].model) || strcmp(soc, macs[i].chip)) continue;
    if (macs[i].family == 8 && f.supports_apple8 && !f.supports_apple9 &&
        !f.supports_apple10 && f.supports_apple11 != 1) f.target = "metal-m2-max";
    if (macs[i].family == 10 && f.supports_apple10 && f.supports_apple11 == 0) f.target = "metal-apple10";
    if (macs[i].family == 11 && f.supports_apple11 == 1) f.target = "metal-apple11";
    break;
  }
#else
  (void)dev;
#endif
  return f;
}
#endif
#endif
