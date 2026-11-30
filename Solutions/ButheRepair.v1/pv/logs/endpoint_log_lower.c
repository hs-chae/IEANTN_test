/* Copyright (c) 2026 IEANTN contributors. Apache-2.0.
   Endpoint logarithm program: the two numerical helper bodies are reused
   byte-for-byte from the frozen finite theta source. */
#include <stdint.h>
#include <stdio.h>
uint64_t anchor_atanh_lower(uint64_t z) {
  uint64_t term = z;
  uint64_t total = 0ULL;
  uint64_t j = 0ULL;
  while (j < 14ULL) {
    total = (total + (term / ((2ULL * j) + 1ULL)));
    term = ((term * z) / 1000000000ULL);
    term = ((term * z) / 1000000000ULL);
    j = (j + 1ULL);
  }
  return (2ULL * total);
}
uint64_t anchor_log_lower(uint64_t n) {
  uint64_t power = 1ULL;
  uint64_t exponent = 0ULL;
  while ((2ULL * power) <= n) {
    power = (2ULL * power);
    exponent = (exponent + 1ULL);
  }
  uint64_t z = ((1000000000ULL * (n - power)) / (n + power));
  return ((exponent * anchor_atanh_lower(333333333ULL)) + anchor_atanh_lower(z));
}
uint64_t endpoint_log_lower(uint64_t n) {
  if (n < 2ULL) { return 18446744073709551615ULL; }
  if (n > 10000000ULL) { return 18446744073709551615ULL; }
  return anchor_log_lower(n);
}
uint64_t endpoint_log_example(void) {
  return endpoint_log_lower(10000000ULL);
}
int main(void) {
  printf("%llu\n", (unsigned long long)endpoint_log_example());
  return 0;
}
