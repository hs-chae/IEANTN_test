#include <lean/lean.h>
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "dispatch.h"

extern void lean_initialize(void);
extern lean_object *initialize_arm64_Arm64_Trusted_ISA_Decode(uint8_t builtin);
extern lean_object *lp_arm64_Arm64_decode(lean_object *word);

enum { REJECT = 256, COLUMNS = 257 };
static uint64_t counts[PAIR_COUNT][COLUMNS];

static int init_decoder(void) {
    if (sizeof(void *) < 8) return 2;
    lean_initialize();
    lean_object *result = initialize_arm64_Arm64_Trusted_ISA_Decode(1);
    if (lean_io_result_is_error(result)) return 3;
    lean_dec(result);
    lean_io_mark_end_initialization();
    return 0;
}

/* BitVec 32 erases to a boxed Nat. Every UInt32 fits the inline Nat representation
   on this LP64 runtime. The returned Option Instr is allocated by the upstream
   decoder. Empty and nonempty distinguished solely by its runtime constructor. */
static unsigned decode_tag(uint32_t word) {
    lean_object *result = lp_arm64_Arm64_decode(lean_box((size_t)word));
    unsigned tag = lean_is_scalar(result) ? REJECT : lean_obj_tag(lean_ctor_get(result, 0));
    lean_dec(result);
    return tag;
}

static int number(const char *s, uint64_t *value) {
    char *end;
    errno = 0;
    *value = strtoull(s, &end, 0);
    return !errno && *s && !*end;
}

int main(int argc, char **argv) {
    if (init_decoder()) return 2;
    if (argc == 2 && strcmp(argv[1], "--probes") == 0) {
        uint32_t word;
        while (scanf("%" SCNx32, &word) == 1) printf("%08" PRIx32 "\t%u\n", word, decode_tag(word));
        return ferror(stdin) || ferror(stdout);
    }
    uint64_t start, stop;
    if (argc != 4 || !number(argv[1], &start) || !number(argv[2], &stop) ||
        start >= stop || stop > (UINT64_C(1)<<32) || (start & 7) || (stop & 7)) return 2;
    size_t octets = (size_t)((stop-start)/8);
    uint8_t *bitmap = calloc(octets, 1);
    if (!bitmap) return 3;
    uint64_t current = start;
    while (current < stop) {
        int index = ROOT_NODE;
        uint32_t last_mask = UINT32_C(0x80000000);
        while (index >= 0) {
            struct Node node = nodes[index];
            last_mask = node.mask;
            index = (current & last_mask) ? node.one : node.zero;
        }
        int row = -1-index;
        uint64_t endpoint = (current | (last_mask-1)) + 1;
        if (endpoint > stop) endpoint = stop;
        for (; current < endpoint; ++current) {
            unsigned tag = decode_tag((uint32_t)current);
            ++counts[row][tag];
            if (tag != REJECT) bitmap[(current-start)>>3] |= (uint8_t)(1u << (current & 7));
        }
    }
    FILE *file = fopen(argv[3], "wb");
    if (!file || fwrite(bitmap, 1, octets, file) != octets || fclose(file)) return 4;
    free(bitmap);
    for (int r = 0; r < PAIR_COUNT; ++r)
        for (unsigned t = 0; t < COLUMNS; ++t)
            if (counts[r][t]) printf("%d\t%u\t%" PRIu64 "\n", r, t, counts[r][t]);
    return ferror(stdout);
}
