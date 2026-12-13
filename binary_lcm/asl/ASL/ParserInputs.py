"""Load the exact XML character data for the Lean certificates from a pinned file."""
import argparse
import hashlib
from pathlib import Path
import xml.etree.ElementTree as ET


HELPERS = {
    "align": "shared/functions/common/Align",
    "extend": "shared/functions/common/Extend",
    "minimum": "shared/functions/common/Min",
    "createDescriptor": "shared/functions/memory/CreateAccessDescriptor",
    "decodeShift": "aarch64/instrs/integer/shiftreg/DecodeShift",
    "decodeRegExtend": "aarch64/instrs/extendreg/DecodeRegExtend",
    "zeroExtend": "shared/functions/common/ZeroExtend",
    "signExtend": "shared/functions/common/SignExtend",
    "uint": "shared/functions/common/UInt",
    "sint": "shared/functions/common/SInt",
    "addWithCarry": "shared/functions/integer/AddWithCarry",
    "intHelper": "shared/functions/common/Int",
    "roundTowardsZero": "shared/functions/common/RoundTowardsZero",
    "roundUp": "shared/functions/common/RoundUp",
    "roundDown": "shared/functions/common/RoundDown",
    "isZero": "shared/functions/common/IsZero",
    "zeros": "shared/functions/common/Zeros",
    "replicate": "shared/functions/common/Replicate",
}


OPERATIONS = {
    "umulh": "ea2aca7150c5789053e9adba29109dff069af0257890c3c88b97f12618663d8b",
    "madd": "de75162e863b6f979f0feed454d4987f0820b6b18fe1d74ead2d5a32b53c92e7",
    "msub": "d5a63b6ab7cebcd1c0dd1c8b654826cc9a36ec9546679499ed8642d80ee7e7c0",
    "udiv": "c98ea0baf6ed74f44c4cd1c2901f439481f9a6345c65cc9a37d3cadaf5c5054f",
}

def generate(xml_path: Path, output: Path) -> None:
    xml = xml_path.read_bytes()
    expected = "a6e491c9c4f1f8ef654fab54dabaa2e303ba2851e4681015588111d6c525c88a"
    if hashlib.sha256(xml).hexdigest() != expected:
        raise ValueError("wrong v8.6-A 2019-12 shared_pseudocode.xml digest")
    root = ET.fromstring(xml)
    definitions = []
    entries = [(name, path, root.findall(f".//ps[@name='{path}']/pstext"))
               for name, path in HELPERS.items()]
    for name, digest in OPERATIONS.items():
        path = xml_path.parent / f"{name}.xml"
        xml = path.read_bytes()
        if hashlib.sha256(xml).hexdigest() != digest:
            raise ValueError(f"incorrect official operation digest for {name}")
        entries.append((name, str(path), ET.fromstring(xml).findall(".//ps[@secttype='Operation']/pstext")))
    for name, path, elements in entries:
        if len(elements) != 1:
            raise ValueError(f"expected one pstext for {path}, found {len(elements)}")
        raw = "".join(elements[0].itertext())
        if '"###' in raw:
            raise ValueError(f"unexpected Lean raw-string delimiter in {path}")
        definitions.append(f'def {name} : String := r###"{raw}"###\n')
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text("namespace BinaryLCM.ASL.Inputs\n" + "\n".join(definitions) +
                      "end BinaryLCM.ASL.Inputs\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("xml", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    generate(args.xml, args.output)
