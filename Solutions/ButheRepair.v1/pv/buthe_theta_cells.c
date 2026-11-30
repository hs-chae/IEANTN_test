/* Copyright (c) 2026 IEANTN contributors. Apache-2.0.
   Replacement finite theta program; formal completion recorded separately.
   Arithmetic/log and prime-power helpers reused unchanged from RHFrontier. */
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
uint64_t psi_prime_power_base(uint64_t n) {
  if (n < 2ULL) { return 0ULL; }
  uint64_t p = 2ULL;
  while (p <= (n / p)) {
    if ((n % p) == 0ULL) {
      while ((n % p) == 0ULL) { n = (n / p); }
      if (n == 1ULL) { return p; }
      return 0ULL;
    }
    p = (p + 1ULL);
  }
  return n;
}
uint64_t theta_check_endpoint_cells(void) {
  uint64_t n = 2ULL;
  uint64_t lower = 0ULL;
  uint64_t terms = 0ULL;
  while (n <= 12000ULL) {
    uint64_t before = lower;
    uint64_t p = psi_prime_power_base(n);
    if (p == n) {
      lower = (lower + anchor_log_lower(p));
      terms = (terms + 1ULL);
    }
    uint64_t deficit = 0ULL;
    if (lower < (1000000000ULL * (n + 1ULL))) {
      deficit = ((1000000000ULL * (n + 1ULL)) - lower);
    }
    uint64_t units = ((deficit + 9999ULL) / 10000ULL);
    if (units > 1000000000ULL) { return n; }
    if (n >= 1423ULL) {
      if ((units * units) > ((196363ULL * 196363ULL) * (n + 1ULL))) { return n; }
    }
    if (n >= 1427ULL) {
      if ((units * units) > ((195000ULL * 195000ULL) * (n + 1ULL))) { return n; }
    }
    uint64_t left = 0ULL;
    if (before < (1000000000ULL * n)) { left = ((1000000000ULL * n) - before); }
    uint64_t leftunits = ((left + 9999ULL) / 10000ULL);
    if (leftunits > 1000000000ULL) { return n; }
    if (n >= 1000ULL) {
      if (p == n) {
      if ((leftunits * leftunits) > ((210000ULL * 210000ULL) * n)) { return n; }
      }
    }
    n = (n + 1ULL);
  }
  return 0ULL;
}
int main(void) {
  printf("%llu\n", (unsigned long long)theta_check_endpoint_cells());
  return 0;
}
