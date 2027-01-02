// SPDX-License-Identifier: 0BSD
#include <stdint.h>
#include <stdio.h>
#include <inttypes.h>
#include "program.h"

IDRIS_RT_TEST_PROGRAM("roundtrip", 256 * 1024);
static void body(void) {
  const int64_t k = INT64_C(1) << 62;
  const int64_t inputs[] = {0, 1, k-1, k, INT64_MAX, -k, -k-1, INT64_MIN};
  for (size_t i = 0; i < sizeof(inputs) / sizeof(*inputs); ++i) {
    const int64_t x = inputs[i];
    const int64_t decoded = idris_rt_big_to_int(idris_rt_small_word(x));
    printf("%" PRId64 "\t%" PRId64 "\n", x, decoded);
  }
  fflush(stdout);
}

int main(int argc, char **argv) {
  idris_rt_test_start(body, argc, argv);
}
