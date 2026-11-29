/* Copyright (c) 2026 IEANTN contributors. Apache-2.0.
   Source program for all closed floor cells 101..12000; two-term log; endpoint-normalized coefficient 8032351/10000000. The claim is unconditional;
   Lean mathematical/source semantics completion is recorded separately. */
#include <stdint.h>
#include <stdio.h>
uint64_t anchor_bin(uint64_t q) {
  if (q < 12ULL) {
    if (q < 10ULL) {
      if (q == 8ULL) { return 0ULL; }
      return 117783035ULL;
    }
    if (q == 10ULL) { return 223143551ULL; }
    return 318453731ULL;
  }
  if (q < 14ULL) {
    if (q == 12ULL) { return 405465108ULL; }
    return 485507815ULL;
  }
  if (q == 14ULL) { return 559615787ULL; }
  return 628608659ULL;
}
uint64_t anchor_log_lower(uint64_t n) {
  uint64_t power = 1ULL;
  uint64_t exponent = 0ULL;
  while ((2ULL * power) <= n) {
    power = (2ULL * power);
    exponent = (exponent + 1ULL);
  }
  uint64_t a = (8ULL * n);
  uint64_t q = (a / power);
  uint64_t b = (q * power);
  uint64_t z = ((1000000000ULL * (a - b)) / (a + b));
  uint64_t z2 = ((z * z) / 1000000000ULL);
  uint64_t third = ((z * z2) / 3000000000ULL);
  return (((exponent * 693147180ULL) + anchor_bin(q)) + (2ULL * (z + third)));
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
uint64_t psi_check_endpoint_cells(void) {
  uint64_t n = 2ULL;
  uint64_t lower = 0ULL;
  uint64_t terms = 0ULL;
  while (n <= 12000ULL) {
    uint64_t p = psi_prime_power_base(n);
    if (p > 0ULL) {
      lower = (lower + anchor_log_lower(p));
      terms = (terms + 1ULL);
    }
    if (n >= 101ULL) {
      uint64_t upper = (lower + (320ULL * terms));
      uint64_t above = 0ULL;
      uint64_t below = 0ULL;
      if (upper > (1000000000ULL * n)) { above = (upper - (1000000000ULL * n)); }
      if (lower < (1000000000ULL * (n + 1ULL))) { below = ((1000000000ULL * (n + 1ULL)) - lower); }
      uint64_t ml = ((above + 99ULL) / 100ULL);
      uint64_t mr = ((below + 99ULL) / 100ULL);
      if (ml > 1000000000ULL) { return n; }
      if (mr > 1000000000ULL) { return n; }
      uint64_t left = ml;
      uint64_t right = mr;
      if ((left * left) > ((8032351ULL * 8032351ULL) * n)) { return n; }
      if ((right * right) > ((8032351ULL * 8032351ULL) * (n + 1ULL))) { return n; }
    }
    n = (n + 1ULL);
  }
  return 0ULL;
}
int main(void) {
  printf("%llu\n", (unsigned long long)psi_check_endpoint_cells());
  return 0;
}
