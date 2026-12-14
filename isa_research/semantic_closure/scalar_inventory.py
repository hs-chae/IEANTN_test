"""Classify the four arithmetic families at every precision in every executable mapping."""
import json
from pathlib import Path
from workload_words import images

HERE = Path(__file__).resolve().parent
RECORD = HERE/'evidence/scalar-elf.json'
# All ftype variants of the four XML classes (checked in ScalarRawInventory.lean).
TAGS = {0x1e202800:'add', 0x1e203800:'sub', 0x1e200800:'mul', 0x1e201800:'div'}


def inventory(spec):
    result = {}
    for elf,digest,segments in images(spec):
        entries = []
        for start,words in segments.items():
            for i,w in enumerate(words):
                op = TAGS.get(w & 0xff20fc00)
                if op is None:
                    continue
                if (w>>22)&3 != 1:
                    raise ValueError('additional scalar precision at '+hex(start+4*i))
                entries.append([hex(start+4*i), f'{w:08x}', op])
        result[elf] = {'sha256':digest,'executable_words':sum(map(len,segments.values())),'sites':entries}
    if sum(r['executable_words'] for r in result.values()) != 1553:
        raise ValueError('incomplete scalar executable universe')
    if sum(len(r['sites']) for r in result.values()) != 435:
        raise ValueError('unexpected scalar arithmetic coverage')
    return result


if __name__ == '__main__':
    if inventory(json.loads((HERE/'SCOPE.json').read_text())) != json.loads(RECORD.read_text()):
        raise ValueError('physical scalar arithmetic receipt differs from the frozen ELFs')
