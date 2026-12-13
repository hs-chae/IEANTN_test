"""Embed literal ASCII character data of every selected Execute section."""
import json
from pathlib import Path
import sys
from xml.etree import ElementTree

def generate(cache: Path, out: Path) -> None:
    import hashlib
    lock = json.loads((cache / "source-lock.json").read_text())
    files = sorted({site["file"] for site in json.loads((cache / "decodes.json").read_text())})
    defs = ["namespace BinaryLCM.ASL.OperationSource", "def raw : String → Option (List Nat)"]
    for file in files:
        data = (cache / "xml" / file).read_bytes()
        if hashlib.sha256(data).hexdigest() != lock["member_sha256"][file]:
            raise ValueError(f"{file} differs from the source lock")
        texts = ElementTree.fromstring(data).findall(".//ps[@secttype='Operation']/pstext")
        if len(texts) != 1:
            raise ValueError(f"Expected one Execute body in {file}")
        raw = "".join(texts[0].itertext()).encode("ascii")
        # Each literal is a byte of original character data. Chunking limits Lean's
        # list elaboration depth and preserves line endings and trailing spaces.
        chunks = [str(list(raw[pos:pos + 96])) for pos in range(0, len(raw), 96)]
        defs.append(f'  | {json.dumps(file)} => some ([' + ",\n    ".join(chunks) + "].flatten)")
    out.write_text("\n".join(defs + ["  | _ => none", "end BinaryLCM.ASL.OperationSource", ""]))

if __name__ == "__main__":
    generate(Path(sys.argv[1]), Path(sys.argv[2]))
