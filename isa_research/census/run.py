"""Exact, joined original-DeepMind decoder census. Uses the pinned compiler ABI."""
import argparse
import collections
import concurrent.futures
import csv
import functools
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
BROAD = HERE.parent / "broad"
PIN = "72cffaefbd014bdc9dea1765251eb851cf02914a"
TOTAL = 1 << 32
REJECT = 256


def rows(path, delimiter=","):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter=delimiter))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def dispatch(header, partition):
    ids = {(r["dm_outer"], r["sb_outer"]): i for i, r in enumerate(partition)}
    def rules(name):
        known = rows(BROAD / "data" / (name + "-patterns.csv"))
        return tuple((r["id"], int(r["mask"], 16), int(r["value"], 16)) for r in known) + (
            ("outside", 0, 0),)
    def branch(seq, bit, value):
        remaining = []
        for name, mask, pattern in seq:
            if mask & bit and bool(pattern & bit) != value:
                continue
            mask &= ~bit
            remaining.append((name, mask, pattern & ~bit))
            if not mask:
                break
        return tuple(remaining)
    nodes = []
    @functools.cache
    def node(mask, zero, one):
        if zero == one:
            return zero
        nodes.append((mask, zero, one))
        return len(nodes)-1
    @functools.cache
    def visit(bit, a, b):
        if not a[0][1] and not b[0][1]:
            return -1-ids[(a[0][0], b[0][0])]
        assert bit
        return node(bit, *[visit(bit >> 1, branch(a, bit, high), branch(b, bit, high))
                           for high in (False, True)])
    root = visit(1 << 31, rules("dm"), rules("sb"))
    header.write_text(f"#define ROOT_NODE {root}\n#define PAIR_COUNT {len(ids)}\n" +
                      "static const struct Node {uint32_t mask; int zero, one;} nodes[] = {\n" +
                      "".join(f"{{0x{m:08x}u,{a},{b}}},\n" for m,a,b in nodes) + "};\n")


def prepare(dm, scratch, partition):
    gitrev = subprocess.check_output(["git", "-C", dm, "rev-parse", "HEAD"], text=True).strip()
    assert gitrev == PIN, gitrev
    src = dm / "arm64-semantics/Arm64"
    lib = src / ".lake/build/lib/lean"
    generated = src / ".lake/build/ir/Arm64/Trusted/ISA/Decode.c"
    decode = lib / "arm64_Arm64_Trusted_ISA_Decode.so"
    syntax = lib / "arm64_Arm64_Trusted_ISA_Syntax.so"
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    dispatch(scratch / "dispatch.h", partition)
    worker = scratch / "worker"
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O3", "-I"+str(prefix/"include"),
                    "-I"+str(scratch), HERE/"worker.c", decode, syntax, "-Wl,--no-as-needed",
                    "-L"+str(prefix/"lib/lean"), "-lleanshared", "-Wl,-rpath,"+str(prefix/"lib/lean"),
                    "-o", worker], check=True)
    filehash = lambda path: sha(path.read_bytes())
    return worker, {"pinned_commit": gitrev, "lean": subprocess.check_output(
        ["lean","--version"], text=True).strip(), "decoder_source_sha256": filehash(
        src/"Trusted/ISA/Decode.lean"), "generated_c_sha256": filehash(generated),
        "decoder_shared_library_sha256": filehash(decode), "syntax_shared_library_sha256": filehash(syntax),
        "dispatch_header_sha256": filehash(scratch/"dispatch.h"),
        "outer_partition_sha256": filehash(BROAD/"data/dispatch-partition.csv")}


def controls(worker, tags):
    with gzip.open(BROAD/"data/dm-decode.tsv.gz", "rt") as f:
        cases = list(csv.DictReader(f, delimiter="\t"))
    output = subprocess.run([worker, "--probes"], input="".join(c["word"]+"\n" for c in cases),
                            text=True, check=True, capture_output=True).stdout.splitlines()
    assert len(output) == len(cases)
    for c, line in zip(cases, output):
        w,t = line.split("\t")
        assert w == c["word"]
        expected = re.match(r"Arm64\.Instr\.(\w+)", c["ast"]).group(1) if c["ast"] else "none"
        assert tags[int(t)] == expected, (c, int(t), tags[int(t)])
    return cases


def tsv(path, fields, values):
    with path.open("w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(fields)
        w.writerows(values)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--dm", type=Path, default=Path("/tmp/lcm-isa-upstream-1212"))
    p.add_argument("--jobs", type=int, default=16)
    p.add_argument("--output", type=Path, required=True)
    args = p.parse_args()
    if not 1 <= args.jobs <= 24:
        p.error("--jobs must be in [1,24]")
    args.output.mkdir(parents=True, exist_ok=True)
    partition = rows(BROAD/"data/dispatch-partition.csv")
    syntax_rows = rows(BROAD/"results/dm-syntax.csv")
    tags = {i:r["constructor"] for i,r in enumerate(r for r in syntax_rows if r["type"] == "Instr")}
    tags[REJECT] = "none"
    with tempfile.TemporaryDirectory(prefix="dm-original-census-") as temp:
        scratch = Path(temp)
        worker, provenance = prepare(args.dm, scratch, partition)
        cases = controls(worker, tags)
        start = time.monotonic()
        def scan(shard):
            lo = shard << 24
            path = scratch/f"{shard:02x}.bin"
            result = subprocess.check_output([worker, str(lo), str(lo+(1<<24)), path], text=True)
            counts = {tuple(map(int,k[:2])):int(k[2]) for line in result.splitlines()
                      if (k := line.split("\t"))}
            assert sum(counts.values()) == 1<<24
            return shard, counts
        data = {}
        grand = collections.Counter()
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
            jobs = [ex.submit(scan, i) for i in range(256)]
            for done in concurrent.futures.as_completed(jobs):
                i, counts = done.result()
                data[i] = counts
                grand.update(counts)
                if len(data) % 16 == 0:
                    print(f"{len(data)}/256 joined shards; {len(data)<<24:,} words; "
                          f"{time.monotonic()-start:.1f} s", flush=True)
        for j, r in enumerate(partition):
            actual = sum(n for (row,_),n in grand.items() if row == j)
            assert actual == int(r["words"]), (j,r,actual)
        assert sum(grand.values()) == TOTAL and all(tag in tags for _,tag in grand)
        checks = collections.defaultdict(list)
        for c in cases:
            word = int(c["word"],16)
            checks[word>>24].append((word & ((1<<24)-1), c["result"] == "accepted"))
        totals = collections.Counter()
        for (_, tag), n in grand.items():
            totals[tag] += n
        h = hashlib.sha256()
        shards = []
        with (args.output/"acceptance.bin.gz").open("wb") as dest:
            with gzip.GzipFile(filename="", fileobj=dest, mode="wb", mtime=0, compresslevel=6) as gz:
                for i in range(256):
                    b = (scratch/f"{i:02x}.bin").read_bytes()
                    assert len(b) == 1<<21
                    accept = sum(n for (_,t),n in data[i].items() if t != REJECT)
                    assert int.from_bytes(b, "little").bit_count() == accept
                    assert all(bool(b[w>>3] & (1 << (w&7))) == yes for w,yes in checks[i])
                    h.update(b)
                    gz.write(b)
                    shards.append((f"{i:02x}", 1<<24, accept, (1<<24)-accept, sha(b)))
        tsv(args.output/"shards.tsv", ("top_byte","words","accepted","rejected","bitmap_sha256"), shards)
        tsv(args.output/"counts.tsv", ("dm_outer","sb_outer","result","words"),
            [(partition[r]["dm_outer"],partition[r]["sb_outer"],tags[t],n)
             for (r,t),n in sorted(grand.items())])
        tsv(args.output/"pairs.tsv", ("dm_outer","sb_outer","words","accepted","rejected"),
            [(r["dm_outer"], r["sb_outer"], int(r["words"]),
              int(r["words"])-grand[j,REJECT], grand[j,REJECT]) for j,r in enumerate(partition)])
        tsv(args.output/"ast.tsv", ("result","words"), [(tags[i],totals[i]) for i in tags])
        summary = provenance | {"words":TOTAL, "accepted":TOTAL-totals[REJECT],
            "rejected":totals[REJECT], "outer_pairs":len(partition),
            "predicted_outer_cardinalities_rechecked":len(partition),
            "ast_constructors":len(tags)-1, "inhabited_decoded_constructors":len(totals)-1,
            "upstream_Lean_probe_comparisons":len(cases), "bitmap_bytes":TOTAL//8,
            "bitmap_sha256":h.hexdigest(), "joined_workers":args.jobs,
            "elapsed_seconds":round(time.monotonic()-start,3)}
        (args.output/"summary.json").write_text(json.dumps(summary, indent=2)+"\n")
        print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
