"""Cross original DM's exhaustive bitmap with original HOL support theorem valuations."""
import argparse
import collections
import csv
import functools
import gzip
import hashlib
import json
from pathlib import Path
from verify import Bitmap, rows

HERE = Path(__file__).resolve().parent
CONTROL_TABLE_SHA256 = "a54caab0b590849e2289a1c389d6289e8ade0ff42f8c7208273bc3950c9d1a0c"


def load_dm(results):
    summary = json.loads((results/"summary.json").read_text())
    nodes = Bitmap()
    leaves = []
    digest = hashlib.sha256()
    with gzip.open(results/"acceptance.bin.gz","rb") as f:
        while chunk := f.read(4096):
            assert len(chunk) == 4096
            digest.update(chunk)
            leaves.append(nodes.bytes(chunk))
    assert digest.hexdigest() == summary["bitmap_sha256"] and len(leaves) == 1<<17
    for bit in range(15,32):
        leaves = [nodes.node(bit,lo,hi) for lo,hi in zip(leaves[::2],leaves[1::2])]
    root, = leaves
    @functools.lru_cache(maxsize=262144)
    def at(bit, mask, key, n):
        if n < 2:
            return n << (bit+1-mask.bit_count())
        if not mask:
            return nodes.cardinality(n,bit)
        l,h = nodes.split(n, bit)
        b = 1 << bit
        if mask & b:
            return at(bit-1,mask^b,key & ~b,h if key & b else l)
        if l == h:
            return 2*at(bit-1,mask,key,l)
        return at(bit-1,mask,key,l)+at(bit-1,mask,key,h)
    def cube(mask, key):
        assert key & ~mask == 0
        return at(31,mask,key,root)
    return cube,summary


def logical_values(hol, arm):
    samples = {}
    for r in rows(hol/"logical.tsv","\t"):
        word = int(r["word"], 16)
        assert word & int(arm["mask"],16) == int(arm["value"],16)
        assert r["status"] in ("accepted","rejected"), r["status"]
        fields = {f["name"]: ((word >> f["lsb"]) & ((1<<f["width"])-1)) for f in arm["fields"]}
        k = fields["sf"], fields["N"], fields["imms"]
        if k not in samples:
            samples[k] = set(),r["status"]=="accepted"
        rotations, value = samples[k]
        assert value == (r["status"] == "accepted") and fields["immr"] not in rotations
        rotations.add(fields["immr"])
    assert len(samples)==256 and all(len(v[0])==64 for v in samples.values())
    return {k:v[1] for k,v in samples.items()}


def getbit(bits, j):
    return (bits[j//8] >> (j%8)) & 1


def join(hol, results, out):
    cube, dm = load_dm(results)
    files = ["inventory.json","domain.tsv","domain_facts.tsv","control_table.tsv","logical.tsv"]
    blobs = {f:hashlib.sha256((hol/f).read_bytes()).hexdigest() for f in files}
    assert blobs["control_table.tsv"] == CONTROL_TABLE_SHA256
    inventory = json.loads((hol/"inventory.json").read_text())
    arms = inventory["decoder_branches"]
    domains = rows(hol/"domain.tsv","\t")
    controls = rows(hol/"control_table.tsv","\t")
    facts = (hol/"domain_facts.tsv").read_text().splitlines()
    assert len(arms)==len(domains)==len(controls)==len(facts)==207
    canonical = rows(HERE.parent/"broad/data/sb-patterns.csv")
    assert inventory["fallback"]["result"] == "NONE" and len(canonical)==207
    raw_pairs = rows(results/"pairs.tsv", "\t")
    dm_totals = collections.Counter()
    outer_sizes = collections.Counter()
    for r in raw_pairs:
        dm_totals[r["sb_outer"]] += int(r["accepted"])
        outer_sizes[r["sb_outer"]] += int(r["words"])
    logical = logical_values(hol, arms[4])
    counts = []
    regions = []
    total_controls = 0
    for i,(arm,domain,ctrl,row,fact) in enumerate(zip(arms,domains,controls,canonical,facts),1):
        assert i == int(domain["arm"]) == int(ctrl["arm"]) == arm["index"]
        assert fact.startswith(f"ISA_SUPPORT_{i:03d}\t") and "is_some (decode iw)" in fact
        mask,key = int(domain["mask"],16),int(domain["value"],16)
        assert (mask,key) == (int(arm["mask"],16),int(arm["value"],16)) == (
                             int(row["mask"],16),int(row["value"],16))
        assert all((key ^ kk) & (mask & mm) != 0 for mm,kk in regions), i
        regions.append((mask,key))
        fields = {f["name"]:f for f in arm["fields"]}
        names = ctrl["control_fields_msb_first"].split(",") if ctrl["control_fields_msb_first"] else []
        assert ctrl["control_fields_msb_first"] == domain["control_fields"]
        width = sum(fields[k]["width"] for k in names)
        assert width == int(domain["control_bits"])
        total_controls += 1 << width
        yes = bytes.fromhex(ctrl["accept_lsb_first_hex"])
        pending = bytes.fromhex(ctrl["unresolved_lsb_first_hex"])
        assert len(yes)==len(pending)==((1<<width)+7)//8
        t = collections.Counter()
        native = collections.Counter()
        maskfull = mask
        for name in names:
            f = fields[name]
            bits = ((1<<f["width"])-1)<<f["lsb"]
            assert not(maskfull & bits)
            maskfull |= bits
        factor = 1 << (32-maskfull.bit_count())
        for j in range(1<<width):
            k = j
            cellkey = key
            vals = {}
            for name in reversed(names):
                f = fields[name]
                val = k & ((1<<f["width"])-1)
                vals[name] = val
                cellkey |= val << f["lsb"]
                k >>= f["width"]
            assert k==0
            acc,unresolved = getbit(yes,j), getbit(pending,j)
            assert not unresolved, (i,j)
            native["accepted" if acc else "rejected"] += 1
            if i == 5:
                assert set(vals)=={"N","sf","imms"}
                clean = int(logical[(vals["sf"],vals["N"],vals["imms"])])
                assert acc == clean
            d = cube(maskfull,cellkey)
            assert 0 <= d <= factor
            t["both" if acc else "dm_only"] += d
            t["hol_only" if acc else "neither"] += factor-d
        for flag in ("accepted","rejected","unresolved"):
            assert native[flag] == int(domain[flag+"_controls"])
            assert native[flag]*factor == int(domain[flag+"_words"])
        n = sum(t.values())
        assert n == int(domain["raw_words"]) == 1 << (32-mask.bit_count()) == outer_sizes[row["id"]]
        assert t["both"]+t["dm_only"] == cube(mask,key) == dm_totals[row["id"]]
        counts.append((row["id"], domain["mask"],domain["value"], n,t))
    assert total_controls == 52038
    outside = (1<<32) - sum(n for _,_,_,n,_ in counts)
    d = dm["accepted"] - sum(t["both"]+t["dm_only"] for _,_,_,_,t in counts)
    assert outside == outer_sizes["outside"] and d == dm_totals["outside"]
    counts.append(("outside","","", outside,collections.Counter(dm_only=d,neither=outside-d)))
    allcounts = sum((t for _,_,_,_,t in counts), collections.Counter())
    assert sum(allcounts.values()) == 1<<32 and allcounts["both"]+allcounts["dm_only"]==dm["accepted"]
    out.mkdir(parents=True, exist_ok=True)
    with (out/"joint.tsv").open("w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        labels = ("both","dm_only","hol_only","neither")
        w.writerow(("original_hol_outer","mask","value","words",*labels))
        for row,mask,val,n,t in counts:
            w.writerow((row,mask,val,n,*(t[k] for k in labels)))
    report = {"raw_words":1<<32, "dm_accepted":dm["accepted"],
        "hol_accepted":allcounts["both"]+allcounts["hol_only"],
        **{k:allcounts[k] for k in labels}, "disjoint_HOL_cubes":len(regions),
        "original_HOL_control_valuations":total_controls,
        "outside_HOL_cubes":outside, "outside_HOL_cubes_DM_accepts":d,
        "DM_bitmap_sha256":dm["bitmap_sha256"], "HOL_files_sha256":blobs}
    (out/"joint.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--hol",type=Path,required=True)
    p.add_argument("--results",type=Path,default=HERE/"results")
    p.add_argument("--output",type=Path,default=HERE/"results")
    args = p.parse_args()
    join(args.hol,args.results,args.output)
