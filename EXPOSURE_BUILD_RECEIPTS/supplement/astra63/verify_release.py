"""Read-only integrity check for the separately distributed 2026-12-15 archive and report.
Requires Python 3.11+. Nothing is unpacked, imported or executed from the archive.
"""
import argparse
import hashlib
import io
import json
from pathlib import Path
import tarfile

BASE = Path(__file__).resolve().parent
ARCHIVE = "Astra63.tar.xz"
HASH = "07dc1614ac2aab8628986823959098446dcc1b427816db77fd0ff6c132e6a10d"
MANIFEST = "c340df58cbdeae6a16a0ae0425dca33b613102abc9d1e4162ac0064a5aa994b2"


def need(condition, name):
    if not condition:
        raise ValueError(name)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read_bytes(path, size):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size == size, str(path))
    return path.read_bytes()


def verify(raw):
    need(digest(raw) == HASH, "archive hash")
    files = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r|xz") as archive:
        for obj in archive:
            if obj.isdir():
                continue
            need(obj.isfile() and obj.name.startswith("Astra63/"), "non-file")
            name = obj.name.removeprefix("Astra63/")
            need(name and name not in files and ".." not in name.split("/"), name)
            data = archive.extractfile(obj).read()
            files[name] = digest(data)
            if name == "MANIFEST.json":
                need(files[name] == MANIFEST, "manifest hash")
                manifest = json.loads(data)
            elif name == "evidence/ledger.json":
                ledger = json.loads(data)
            elif name == "evidence/stop.json":
                stop = json.loads(data)
    need(files.pop("MANIFEST.json") == MANIFEST and files == manifest, "inventory")
    need(ledger["external_stop"] == files["evidence/stop.json"], "stop receipt")
    need(ledger["completed_wave"] is False and stop["status"] == "EXTERNAL_STOP", "status")
    need(ledger["launched"] == 16 and stop["paired_checkpoints"] == 18, "pairs")
    need(ledger["dual_reviewed_packets"] == stop["sealed_submissions"] == 36, "reviews")
    print(f"Matched {len(files)} files. The study stopped externally after 18 paired checkpoints.")


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("directory", type=Path, help="directory containing the four numbered parts or one archive")
    a = p.parse_args()
    report = (BASE / "IEANTN-Astra63.html").read_bytes()
    info = json.loads((BASE / "release.json").read_bytes())
    need(digest(report) == info["report_sha256"] and HASH.encode() in report, "report")
    files = info["parts"]
    names = [f"{ARCHIVE}.{i:03d}" for i in range(1, 5)]
    need(sorted(files) == names, "part manifest")
    full = a.directory / ARCHIVE
    parts = [a.directory / n for n in names]
    if full.exists():
        raw = read_bytes(full, 33819912)
        need(digest(raw) == HASH, ARCHIVE)
    if any(f.exists() for f in parts) or not full.exists():
        pieces = []
        for f in parts:
            chunk = read_bytes(f, 8454978)
            need(digest(chunk) == files[f.name], f.name)
            pieces.append(chunk)
        raw = b"".join(pieces)
    verify(raw)


if __name__ == "__main__":
    main()
