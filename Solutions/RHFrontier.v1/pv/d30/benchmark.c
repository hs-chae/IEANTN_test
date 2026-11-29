/* Diagnostic timing harness only; not a premise of any mathematical theorem.
   The included numerical source is unchanged. Volatile function pointers prevent
   an optimizer hoisting repeated pure calls out of the measured loops. */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#define main original_numerical_main
#include SOURCE_FILE
#undef main
static uint64_t (*volatile full_call)(void) = psi_check_endpoint_cells;
static uint64_t (*volatile log_call)(uint64_t) = anchor_log_lower;
static uint64_t timestamp_ns(void) {
  struct timespec t;
  if (clock_gettime(CLOCK_MONOTONIC, &t) != 0) exit(71);
  return (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec;
}
int main(int argc, char **argv) {
  if (argc != 2 || (argv[1][0] != 'f' && argv[1][0] != 'l')) return 70;
  uint64_t checksum = 0;
  for (unsigned warm = 0; warm < 5; ++warm) {
    if (full_call() != 0) return 72;
  }
  uint64_t start = timestamp_ns();
  if (argv[1][0] == 'f') {
    for (unsigned rep = 0; rep < 200; ++rep) {
      uint64_t word = full_call();
      if (word != 0) return 73;
      checksum += word;
    }
  } else {
    for (unsigned rep = 0; rep < 128; ++rep) {
      for (uint64_t n = 2; n <= 12000; ++n) checksum += log_call(n);
    }
  }
  uint64_t elapsed = timestamp_ns() - start;
  printf("%llu %llu\n", (unsigned long long)elapsed, (unsigned long long)checksum);
  return 0;
}
