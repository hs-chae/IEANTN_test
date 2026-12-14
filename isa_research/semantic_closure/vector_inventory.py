"""Census every aligned instruction word of the six frozen executable mappings."""
import json
from pathlib import Path

from workload_words import images

HERE = Path(__file__).resolve().parent
RECORD = HERE/'evidence/vector-elf.json'
# Checked against the XML class+encoding diagrams in VectorInventory.lean.
FAMILIES = {
    'fadd': ((0xbfa0fc00, 0x0e20d400), (0xbfe0fc00, 0x0e401400)),
    'fmul': ((0xbfa0fc00, 0x2e20dc00), (0xbfe0fc00, 0x2e401c00)),
}


def inventory(spec):
    result = {}
    for elf, expected, segments in images(spec):
        hits = []
        mappings = {hex(pc):len(words) for pc,words in segments.items()}
        for pc, words in segments.items():
            for i, word in enumerate(words):
                for name, (normal, half) in FAMILIES.items():
                    if word & half[0] == half[1]:
                        raise ValueError('additional half-precision vector site')
                    if word & normal[0] == normal[1]:
                        if (word>>30)&1 != 1 or (word>>22)&1 != 1:
                            raise ValueError('additional narrow or reserved vector site')
                        hits.append([hex(pc+4*i), f'{word:08x}', name])
        result[elf] = {'sha256':expected, 'mapped_words':mappings, 'two_lane_sites':hits}
    all_sites = [(elf,site[2]) for elf,r in result.items() for site in r['two_lane_sites']]
    if sorted(all_sites) != [('fftw-strict.elf','fadd')] + [('fftw-strict.elf','fmul')]*10:
        raise ValueError('unexpected vector instruction count or ELF')
    if sum(sum(r['mapped_words'].values()) for r in result.values()) != 1553:
        raise ValueError('incomplete executable-mapping census')
    return result


if __name__ == '__main__':
    data = inventory(json.loads((HERE/'SCOPE.json').read_text()))
    if data != json.loads(RECORD.read_text()):
        raise ValueError('vector ELF receipt differs from physical executable segments')
