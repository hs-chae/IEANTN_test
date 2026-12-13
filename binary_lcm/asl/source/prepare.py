#!/usr/bin/env python3
"""Replay the document projection on the pinned Arm archive, outside version control."""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import struct
import sys
import tarfile
import urllib.request
from xml.etree import ElementTree as ET
from xml.parsers import expat

import dom
import shared_bindings

HERE = Path(__file__).resolve().parent
IMAGE = HERE.parents[1] / "image"
sys.path.insert(0, str(IMAGE))
from binding import loaded_image

URL = "https://developer.arm.com/-/media/developer/products/architecture/armv8-a-architecture/2019-12/A64_ISA_xml_v86A-2019-12.tar.gz"
PIN = "723947251538992fcdfc6ca64223f2b410808df25461b012b42997db45edaa65"
MEMBER = "./ISA_A64_xml_v86A-2019-12/"


def digest(data):
    return sha256(data).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def exactly(candidates, context):
    if len(candidates) != 1:
        raise ValueError(f"{context}: expected exactly one match, got {candidates}")
    return candidates[0]


def dimensions(box):
    high = int(box.attrib["hibit"])
    width = int(box.get("width", "1"))
    return high + 1 - width, width


def pattern(box):
    # Empty cells in diagrams are free bits. Parenthesized reserved values in
    # a page diagram are checked strictly on this image; no claim outside it.
    text = "".join(c.text or "x" * int(c.get("colspan", "1")) for c in box.findall("c"))
    return text.replace("(1)", "1").replace("(0)", "0")


def condition(low, width, pat):
    negate = pat.startswith("!= ")
    bits = pat.removeprefix("!= ") or "x" * width
    if len(bits) != width or not re.fullmatch("[01x]+", bits):
        raise ValueError(f"unsupported Arm bit pattern {pat!r} for width {width}")
    mask = int("".join("0" if c == "x" else "1" for c in bits), 2) << low
    value = int(bits.replace("x", "0"), 2) << low
    return mask, value, negate, low + width - 1, width, pat


def guards(boxes):
    return [condition(*dimensions(box), pattern(box)) for box in boxes]


def matches(word, tests):
    return all(((word & mask == value) != invert) for mask, value, invert, *_ in tests)


def lean_list(items):
    return "[" + ", ".join(items) + "]"


def lean_str(s):
    return json.dumps(s, ensure_ascii=False)


def lean_guard(tests):
    return lean_list(f"⟨{m}, {v}, {str(n).lower()}⟩" for m, v, n, *_ in tests if m or n)


def table_name(node):
    return node.get("groupname") or node.get("iclass") or "root"


class Projection:
    def __init__(self, index, page):
        self.page = page
        self.root = index.find("hierarchy")
        self.classes = {e.attrib["id"]: e for e in index.findall("iclass_sect")}
        self.groups = {}
        self.tables = {}
        self.pages = {}
        self.sources = {}

    def decode(self, word):
        node = self.root
        path = []
        while node.findall("node"):
            rows = [(table_name(child), guards(child.findall("decode/box")), child)
                    for child in node.findall("node")]
            label = table_name(node)
            self.groups[label] = [(name, tests) for name, tests, _ in rows]
            name, _, node = exactly([r for r in rows if matches(word, r[1])], f"group {label}")
            path.append(name)
        sec = self.classes[path[-1]]
        if path[-1] not in self.tables:
            positions = {b.get("name"): dimensions(b) for b in sec.findall("regdiagram/box")}
            names = [el.text for el in sec.findall("instructiontable/thead/tr/th[@class='bitfields']")]
            rows = []
            for row in sec.findall("instructiontable/tbody/tr"):
                cols = row.findall("td[@class='bitfield']")
                tests = [condition(*positions[name], col.text or "")
                         for name, col in zip(names, cols, strict=True)]
                rows.append((row.attrib["encname"], tests, row.get("iformfile", ""), row.get("arch_version")))
            self.tables[path[-1]] = rows
        enc, _, file, feature = exactly([r for r in self.tables[path[-1]] if matches(word, r[1])],
                                        f"instruction table {path[-1]}")
        if not file or feature:
            raise ValueError(f"selected unavailable or extension-dependent row {enc}: {feature}")
        if enc not in self.pages:
            root = ET.fromstring(self.page(file))
            pairs = [(iclass, e) for iclass in root.findall("classes/iclass")
                     for e in iclass.findall("encoding") if e.get("name") == enc]
            iclass, encnode = exactly(pairs, enc)
            boxes = iclass.findall("regdiagram/box")
            fields = [(b.attrib["name"], *dimensions(b)) for b in boxes if "name" in b.attrib]
            tests = guards(boxes + encnode.findall("box"))
            self.pages[enc] = file, tests, fields
            sites = iclass.findall("ps_section/ps/pstext") + root.findall("ps_section/ps/pstext")
            self.sources[file] = [(s.get("section"), "".join(s.itertext())) for s in sites]
        file, tests, fields = self.pages[enc]
        if not matches(word, tests):
            raise ValueError(f"instruction-page encoding diagram mismatch at {word:#x}")
        return {"word": f"{word:08x}", "hierarchy": path, "encoding": enc, "file": file,
                "fields": {name: (word >> low) % 2**width for name, low, width in fields}}

    def lean(self):
        # Data-only module. No tactic, theorem, evaluator, or code snippets loaded from XML.
        lines = ["import ASL.DecodeModel", "", "namespace BinaryLCM.ASL.Tables", ""]
        def table(fun, tables):
            lines.append(f"def {fun} : String → List Row")
            for key, rows in sorted(tables.items()):
                lines.append(f"  | {lean_str(key)} => [")
                lines.append(",\n".join(f"    ⟨{lean_str(r[0])}, {lean_guard(r[1])}⟩" for r in rows))
                lines.append("  ]")
            lines.extend(["  | _ => []", ""])
        table("children", self.groups)
        table("encodings", self.tables)
        lines.append("def page : String → Option Page")
        for enc, (file, tests, fields) in sorted(self.pages.items()):
            fs = lean_list(f"⟨{lean_str(n)}, {lo}, {width}⟩" for n, lo, width in fields)
            lines.append(f"  | {lean_str(enc)} => some ⟨{lean_str(file)}, {lean_guard(tests)}, {fs}⟩")
        lines.extend(["  | _ => none", ""])
        # An independent Lean parser checks every decimal mask against the source
        # bit-pattern spelling and the XML bit positions, including negated guards.
        source = {g for rows in [*self.groups.values(), *self.tables.values()] for r in rows for g in r[1]}
        source.update(g for _, tests, _ in self.pages.values() for g in tests)
        lines.extend(["set_option maxRecDepth 10000", "set_option maxHeartbeats 3000000", "theorem original_pattern_masks : ("])
        for i, (m, v, n, high, width, pat) in enumerate(sorted(source)):
            if i:
                lines.append("  &&")
            lines.append(f"  (readPattern {high} {width} {lean_str(pat)} == some ⟨{m}, {v}, {str(n).lower()}⟩)")
        lines.extend([") = true := by decide", "", "end BinaryLCM.ASL.Tables", ""])
        return "\n".join(lines)


def span_map(data):
    """Return raw byte offsets of every complete pstext in document order."""
    p = expat.ParserCreate()
    spans = []
    start = None
    def begin(tag, attrs):
        nonlocal start
        if tag == "pstext":
            start = p.CurrentByteIndex
    def end(tag):
        nonlocal start
        if tag == "pstext":
            end_pos = data.index(b">", p.CurrentByteIndex) + 1
            if start is None or not data[p.CurrentByteIndex:end_pos].startswith(b"</pstext"):
                raise ValueError("unsupported empty or malformed pstext")
            spans.append((start, end_pos))
            start = None
    p.StartElementHandler, p.EndElementHandler = begin, end
    p.Parse(data, True)
    return spans


def passages(file, data):
    root = ET.fromstring(data)
    result = []
    for (ps, text), (begin, end) in zip(((ps, txt) for ps in root.iter("ps")
                                         for txt in ps.findall("pstext")), span_map(data), strict=True):
        raw = data[begin:end]
        body = "".join(text.itertext()).encode()
        info = {"file": file, "name": ps.attrib["name"], "section": text.attrib["section"],
                "offset": begin, "length": end - begin, "raw_sha256": digest(raw),
                "text_sha256": digest(body),
                "references": sorted({a.attrib["link"] for a in text.iter("a") if "link" in a.attrib})}
        result.append((info, {a.attrib["link"] for a in text.iter("anchor") if "link" in a.attrib}, body))
    return result


def closure(project, get_file, out):
    root_text = []
    roots = set()
    for file, expected in sorted(project.sources.items()):
        for info, _, text in passages(file, get_file(file)):
            if (info["section"], text.decode()) not in expected:
                continue
            root_text.append(info)
            roots.update(info["references"])
    helpers = passages("shared_pseudocode.xml", get_file("shared_pseudocode.xml"))
    anchors = defaultdict(set)
    for i, (_, defs, _) in enumerate(helpers):
        for anchor in defs:
            anchors[anchor].add(i)
    reached, unresolved, pending = set(), set(), list(roots)
    while pending:
        symbol = pending.pop()
        if symbol not in anchors:
            unresolved.add(symbol)
        for i in anchors.get(symbol, set()) - reached:
            reached.add(i)
            pending.extend(helpers[i][0]["references"])
    all_info = root_text + [helpers[i][0] for i in sorted(reached)]
    write_json(out / "source-closure.json", {"passages": all_info, "unresolved_links": sorted(unresolved),
               "scope": "Syntactic transitive XML link closure of selected Decode/Postdecode/Execute passages. Overloads and both accessors in a shared body are included."})
    return {"root_passages": len(root_text), "shared_passages": len(reached),
            "unresolved_links": sorted(unresolved), "closure_sha256": digest((out/"source-closure.json").read_bytes())}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path)
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    out = args.out.resolve()
    xml, mod = out / "xml", out / "ASL"
    for dest in (xml, mod):
        dest.mkdir(parents=True, exist_ok=True)
    archive = args.archive or out / URL.split("/")[-1]
    if not archive.exists() and not args.archive:
        with urllib.request.urlopen(URL, timeout=120) as result:
            data = result.read()
        if digest(data) != PIN:
            raise ValueError("downloaded archive SHA-256 mismatch")
        archive.write_bytes(data)
    if digest(archive.read_bytes()) != PIN:
        raise ValueError("Arm archive SHA-256 mismatch")
    files = {}
    with tarfile.open(archive) as tar:
        def get_file(file):
            if file not in files:
                data = tar.extractfile(MEMBER + file).read()
                files[file] = digest(data)
                (xml / file).write_bytes(data)
            return (xml / file).read_bytes()
        for file in ["encodingindex.xml", "shared_pseudocode.xml", "notice.xml", "versions.txt", "git_versions.txt"]:
            get_file(file)
        project = Projection(ET.fromstring(get_file("encodingindex.xml")), get_file)
        _, image = loaded_image((IMAGE / "primecover.elf").read_bytes())
        words = [v for v, in struct.iter_unpack("<I", image)]
        certificates = [project.decode(w) for w in words]
        (mod/"DecodeTables.lean").write_text(project.lean())
        dom.produce(get_file, set(project.tables), set(project.sources), mod)
        dom.certificates(certificates, mod)
        dom.source_checks(certificates, mod)
        dom.operation_bytes(certificates, get_file, mod)
        text_defs = ["namespace BinaryLCM.ASL.LocalSource", "", "def passages : String → List String"]
        for file, sites in sorted(project.sources.items()):
            raw = [value for role, value in sites if role in {"Decode", "Postdecode"}]
            text_defs.append(f"  | {lean_str(file)} => {lean_list(lean_str(x) for x in raw)}")
        text_defs.extend(["  | _ => []", "end BinaryLCM.ASL.LocalSource", ""])
        (mod/"DecodeSource.lean").write_text("\n".join(text_defs))
        write_json(out/"decodes.json", certificates)
        summary = closure(project, get_file, out)
        helper_names = {p["name"] for p in json.loads((out/"source-closure.json").read_text())["passages"]
                        if p["file"] == "shared_pseudocode.xml"}
        dom.produce(get_file, set(), set(), mod, shared_names=helper_names)
        shared_bindings.generate(mod, helper_names)
        shared_bindings.lane_checks(certificates, mod)
    manifest = {"archive_url": URL, "archive_sha256": PIN, "member_prefix": MEMBER,
                "member_sha256": files, "routine_sha256": digest(image),
                "site_count": len(words), "hierarchy_tables": len(project.groups),
                "instruction_tables": len(project.tables), "encodings": sorted(project.pages), **summary,
                "decodes_sha256": digest((out/"decodes.json").read_bytes()),
                "decode_tables_sha256": digest((mod/"DecodeTables.lean").read_bytes()),
                "decode_text_module_sha256": digest((mod/"DecodeSource.lean").read_bytes()),
                "dom_sha256": digest((mod/"DecodeDocuments.lean").read_bytes()),
                "library_dom_sha256": digest((mod/"DecodeSharedDocument.lean").read_bytes())}
    write_json(out/"source-lock.json", manifest)
    lock = HERE / "source-lock.json"
    if lock.read_bytes() != (out/"source-lock.json").read_bytes():
        raise ValueError("source manifest differs from pinned lock")
    print(f"Arm ASL {PIN[:12]}: {len(words)} sites, {len(project.pages)} encodings; {summary['root_passages']} source texts, {summary['shared_passages']} shared bodies; {len(summary['unresolved_links'])} unresolved links.")

if __name__ == "__main__":
    main()
