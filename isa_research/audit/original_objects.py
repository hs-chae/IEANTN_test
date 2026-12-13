"""Check the local original-arm64 modules used for the proof against a clean pinned build."""

import hashlib
from pathlib import Path
import sys


def records(clean, queried):
    relative = Path("arm64-semantics/Arm64/.lake/build/lib/lean")
    built, used = clean / relative, queried / relative
    modules = ("Syntax", "Decode", "Memory", "State", "Float", "SimdFp", "Eval", "Semantics")
    paths = [Path("Arm64/Trusted/ISA") / (name + suffix)
             for name in modules for suffix in (".olean", ".olean.private")]
    paths.extend(Path("arm64_Arm64_Trusted_ISA_" + name + ".so")
                 for name in modules if name != "Semantics")
    print("artifact\tclean_sha256\tqueried_sha256")
    for path in paths:
        fresh = hashlib.sha256((built / path).read_bytes()).hexdigest()
        previous = hashlib.sha256((used / path).read_bytes()).hexdigest()
        print(f"{path}\t{fresh}\t{previous}")
        if fresh != previous:
            raise ValueError(f"original model build differs at {path}")


if __name__ == "__main__":
    records(*map(Path, sys.argv[1:]))
