/* Copyright (c) 2026 IEANTN contributors. Apache-2.0.
   Fixed mathematical application: closed prime count and theta/log anchors at 2657.
   Arithmetic is uint64_t; source-first verification is a separate Lean obligation. */
#include <stdint.h>
#include <stdio.h>

uint64_t anchor_is_prime(uint64_t n) {
  if (n < 2ULL) { return 0ULL; }
  uint64_t d = 2ULL;
  while (d <= (n / d)) {
    if ((n % d) == 0ULL) { return 0ULL; }
    d = (d + 1ULL);
  }
  return 1ULL;
}
uint64_t anchor_prime_count(void) {
  uint64_t n = 2ULL;
  uint64_t count = 0ULL;
  while (n <= 2657ULL) {
    count = (count + anchor_is_prime(n));
    n = (n + 1ULL);
  }
  return count;
}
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
uint64_t anchor_theta_lower(void) {
  uint64_t n = 2ULL;
  uint64_t total = 0ULL;
  while (n <= 2657ULL) {
    if (anchor_is_prime(n) > 0ULL) { total = (total + anchor_log_lower(n)); }
    n = (n + 1ULL);
  }
  return total;
}
uint64_t anchor_log_2657_lower(void) { return anchor_log_lower(2657ULL); }
uint64_t anchor_harmonic_10000_lower(void) {
  uint64_t n = 1ULL;
  uint64_t total = 0ULL;
  while (n <= 10000ULL) {
    total = (total + (1000000000ULL / n));
    n = (n + 1ULL);
  }
  return total;
}
uint64_t anchor_log_10000_lower(void) { return anchor_log_lower(10000ULL); }
int main(void) {
  printf("%llu\n", (unsigned long long)anchor_prime_count());
  printf("%llu\n", (unsigned long long)anchor_theta_lower());
  printf("%llu\n", (unsigned long long)anchor_log_2657_lower());
  printf("%llu\n", (unsigned long long)anchor_harmonic_10000_lower());
  printf("%llu\n", (unsigned long long)anchor_log_10000_lower());
  return 0;
}
