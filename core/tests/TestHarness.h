// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Shared test assertions, checked native runner, and GPU kernel builders.
#ifndef IDR_TESTS_HARNESS_H
#define IDR_TESTS_HARNESS_H

#include "UOp.h"

#include <string>

namespace idr::tst {

extern int gFailures;
extern int gChecks;

void checkImpl(bool cond, const char *expr, const std::string &msg, int line);

#define CHECK(cond, msg) ::idr::tst::checkImpl((cond), #cond, (msg), __LINE__)

struct RunResult {
  int exitCode = -1;
  int termSignal = 0;
  std::string out;
  std::string err;
};

Result<RunResult> compileLinkAndRunChecked(UIRModule mod, const std::string &tag,
                                           bool skipRewrite = false);
UIRModule buildSaxpyModule();
UIRModule buildReduceModule();
UIRModule buildGemmModule();

void testCodecAndVerifier();
void testPropsAndRewrite();
void testLayoutDefuncMemoryTail();
void testMetalGpuLive();
void testNvidiaPtxAmpere();
void testAmdZen3Codegen();
void testNativeCheckedExecutables();

} // namespace idr::tst

#endif // IDR_TESTS_HARNESS_H
