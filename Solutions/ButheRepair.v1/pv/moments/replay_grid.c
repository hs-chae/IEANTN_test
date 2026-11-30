/* Physical replay harness only. The source-verified numerical function is linked
   unchanged from prime_block_moment.c; this stdin/stdout adapter is outside the
   Lean scalar-C model and is covered by the documented trusted runtime boundary. */
#include <stdint.h>
#include <stdio.h>
uint64_t prime_block_moment(uint64_t lo, uint64_t len);
int main(void) {
  unsigned long long lo, len;
  int fields;
  while ((fields = scanf("%llu %llu", &lo, &len)) == 2) {
    printf("%llu\n", (unsigned long long)prime_block_moment((uint64_t)lo,(uint64_t)len));
  }
  if (fields != EOF || ferror(stdin) || fflush(stdout) != 0) return 2;
  return 0;
}
