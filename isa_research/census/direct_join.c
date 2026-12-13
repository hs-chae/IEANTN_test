/* Independently recount the original-HOL cubes by visiting their free-bit assignments
   in numerical order. For each actual word, look up DM's archived acceptance bit. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>
#include "hol_guards.h"

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    FILE *in = fopen(argv[1], "rb");
    size_t length = (size_t)1 << 29;
    uint8_t *dm = malloc(length);
    if (!in || !dm || fread(dm,1,length,in) != length || fgetc(in) != EOF) return 3;
    fclose(in);
    for (unsigned row = 0; row < HOL_ARMS; ++row) {
        struct Arm a = arms[row];
        uint32_t freebits = ~a.mask, subset = 0;
        uint64_t count[4] = {0,0,0,0};
        uint32_t first[4] = {0,0,0,0};
        do {
            uint32_t w = a.value | subset;
            unsigned valuation = 0;
            for (unsigned k = a.first; k < a.end; ++k) {
                struct Field field = fields[k];
                valuation = (valuation << field.width) | ((w >> field.lsb) & field.mask);
            }
            unsigned h = (truth[a.offset + (valuation >> 3)] >> (valuation & 7)) & 1u;
            unsigned d = (dm[w>>3] >> (w&7)) & 1u;
            unsigned cell = 2*d+h;
            if (count[cell]++ == 0) first[cell] = w;
            subset = (subset-freebits) & freebits;
        } while (subset != 0);
        for (unsigned cell=0; cell<4; ++cell)
            if (count[cell]) printf("%u\t%u\t%" PRIu64 "\t%08" PRIx32 "\n",
                                    row+1,cell,count[cell],first[cell]);
    }
    free(dm);
    return ferror(stdout);
}
