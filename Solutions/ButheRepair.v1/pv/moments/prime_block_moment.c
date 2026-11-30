/* Copyright (c) 2026 IEANTN contributors. Apache-2.0.
   Replacement scalar prime-moment producer. This boolean trial-division
   classifier replaces prime-power extraction; its mathematical and source
   correctness must be proved before outputs are accepted as source-first PV. */
#include <stdint.h>
#include <stdio.h>
uint64_t buthe_is_prime(uint64_t n) {
  if (n < 2ULL) { return 0ULL; }
  uint64_t p = 2ULL;
  while (p <= (n / p)) {
    if ((n % p) == 0ULL) { return 0ULL; }
    p = (p + 1ULL);
  }
  return 1ULL;
}
uint64_t prime_block_moment(uint64_t lo, uint64_t len) {
  if (lo < 2ULL) { return 18446744073709551615ULL; }
  if (lo > 10000000ULL) { return 18446744073709551615ULL; }
  if (len == 0ULL) { return 18446744073709551615ULL; }
  if (len > 1024ULL) { return 18446744073709551615ULL; }
  if (len > (10000001ULL - lo)) { return 18446744073709551615ULL; }
  uint64_t i = 0ULL;
  uint64_t n = lo;
  uint64_t count = 0ULL;
  uint64_t total = 0ULL;
  while (i < len) {
    if (buthe_is_prime(n) > 0ULL) {
      count = (count + 1ULL);
      total = (total + n);
    }
    n = (n + 1ULL);
    i = (i + 1ULL);
  }
  return ((count * 100000000000000ULL) + total);
}
uint64_t prime_block_example(void) {
  return prime_block_moment(12001ULL, 1024ULL);
}
int main(void) {
  printf("%llu\n", (unsigned long long)prime_block_example());
  return 0;
}
