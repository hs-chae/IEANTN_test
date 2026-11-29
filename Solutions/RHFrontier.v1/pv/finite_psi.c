/* Copyright (c) 2026 IEANTN contributors. Apache-2.0.
   Source program for all closed floor cells 101..10000. The claim is unconditional;
   Lean mathematical/source semantics completion is recorded separately. */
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
uint64_t psi_check_cells(uint64_t numerator, uint64_t denominator) {
  uint64_t n = 2ULL;
  uint64_t lower = 0ULL;
  uint64_t terms = 0ULL;
  while (n <= 10000ULL) {
    uint64_t p = psi_prime_power_base(n);
    if (p > 0ULL) {
      lower = (lower + anchor_log_lower(p));
      terms = (terms + 1ULL);
    }
    if (n >= 101ULL) {
      uint64_t upper = (lower + (896ULL * terms));
      uint64_t above = 0ULL;
      uint64_t below = 0ULL;
      if (upper > (1000000000ULL * n)) { above = (upper - (1000000000ULL * n)); }
      if (lower < (1000000000ULL * (n + 1ULL))) { below = ((1000000000ULL * (n + 1ULL)) - lower); }
      uint64_t error = above;
      if (below > error) { error = below; }
      uint64_t milli = ((error + 999999ULL) / 1000000ULL);
      if (milli > 2000000ULL) { return n; }
      uint64_t left = (milli * denominator);
      uint64_t right = (1000ULL * numerator);
      if ((left * left) > ((right * right) * n)) { return n; }
    }
    n = (n + 1ULL);
  }
  return 0ULL;
}
uint64_t psi_finite_0804(void) { return psi_check_cells(201ULL, 250ULL); }
int main(void) {
  printf("%llu\n", (unsigned long long)psi_finite_0804());
  return 0;
}
