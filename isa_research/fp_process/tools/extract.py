"""Re-extract the entry, producer, constants, and wrapper from the issued ELF64."""
import hashlib
from pathlib import Path
import re
import struct
import sys

HERE = Path(__file__).resolve().parents[1]
ELF = HERE.parent / "fp/inputs/fftw-scalar.elf"
PIN = "32ac33f10d6eb1017f633b911970224337fe1994146f5134237d8269b8aea9a1"

def emit():
    data = ELF.read_bytes()
    assert hashlib.sha256(data).hexdigest() == PIN
    assert data[:6] == b"\x7fELF\x02\x01" and struct.unpack_from("<H", data, 18)[0] == 183
    start, phoff = struct.unpack_from("<QQ", data, 24)
    phsize, num = struct.unpack_from("<HH", data, 54)
    assert start == 0x430000
    loads = {}
    for i in range(num):
        typ, flags, off, addr, _, filelen, memlen, _ = struct.unpack_from(
            "<IIQQQQQQ", data, phoff+i*phsize)
        if typ == 1:
            assert filelen == memlen
            loads[addr] = (flags, data[off:off+filelen])
    assert set(loads) == {0x400000,0x420000,0x430000}
    assert [loads[a][0] for a in sorted(loads)] == [5,4,5]
    # Independent binding from all earlier Lean producer/constant bytes to PT_LOAD spans.
    frozen = (HERE.parent / "fp/FreshFP/ScalarImage.lean").read_text()
    arrays = re.findall(r"0x([0-9a-f]+),#\[([^\]]+)\]", frozen, re.S)
    assert len(arrays)==2
    for addr, literal in arrays:
        assert bytes.fromhex("".join(re.findall(r"0x([0-9a-f]{2})", literal))) == loads[int(addr,16)][1]
    stub = ", ".join(f"0x{b:02x}" for b in loads[start][1])
    result = ("import FreshFP.Scalar\nnamespace ScalarProcess\nopen FreshFP\n"
              f"def harness : Image := ⟨0x{start:x}, #[{stub}], 0, #[]⟩\nend ScalarProcess\n")
    return result

if __name__ == "__main__":
    target = HERE/"ScalarProcess/Image.lean"
    if sys.argv[1:] == ["--check"]:
        assert target.read_text() == emit()
    else:
        target.write_text(emit())
