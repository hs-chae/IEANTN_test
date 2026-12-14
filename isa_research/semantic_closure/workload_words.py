"""Read each word the frozen six ELF files map executable."""
from pathlib import Path
import struct

from identity import sha

HERE = Path(__file__).resolve().parent


def images(spec):
    paths = {HERE.parent/'fp/inputs'/name: digest for name,digest in spec['artifacts'].items()}
    paths[HERE.parents[1]/'binary_lcm/image/primecover.elf'] = spec['integer_artifact']['elf_sha256']
    for path, expected in sorted(paths.items()):
        data = path.read_bytes()
        h = struct.unpack_from('<16sHHIQQQIHHHHHH', data)
        if sha(path) != expected or h[0][:6] != b'\x7fELF\x02\x01' or h[2] != 183 or h[9] != 56:
            raise ValueError('wrong AArch64 ELF '+path.name)
        segments = {}
        for j in range(h[10]):
            ty,flags,off,pc,_,size,mem,_ = struct.unpack_from('<IIQQQQQQ',data,h[5]+j*h[9])
            if ty != 1 or not flags & 1:
                continue
            if pc%4 or size%4 or size != mem or off+size > len(data) or pc in segments:
                raise ValueError('invalid executable mapping in '+path.name)
            if any(pc < a+4*len(words) and a < pc+size for a,words in segments.items()):
                raise ValueError('overlapping executable mappings in '+path.name)
            segments[pc] = [w for w, in struct.iter_unpack('<I',data[off:off+size])]
        yield path.name,expected,segments
