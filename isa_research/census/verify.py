"""Recount the binary acceptance image independently of the C worker's row buckets."""
import argparse
import collections
import csv
import functools
import gzip
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
BROAD = HERE.parent / "broad"


def rows(path, delimiter=","):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter=delimiter))


class Bitmap:
    """Ordered, reduced Boolean diagram. Each variable is a bit of the input word."""
    def __init__(self):
        self.nodes = [(-1, 0, 0), (-1, 1, 1)]
        self.intern = {}

    def node(self, bit, low, high):
        if low == high:
            return low
        key = (bit, low, high)
        if key not in self.intern:
            self.intern[key] = len(self.nodes)
            self.nodes.append(key)
        return self.intern[key]

    @functools.cache
    def octet(self, value):
        xs = [(value >> k) & 1 for k in range(8)]
        for bit in range(3):
            xs = [self.node(bit, x, y) for x,y in zip(xs[::2], xs[1::2])]
        return xs[0]

    @functools.lru_cache(maxsize=16384)
    def bytes(self, data):
        if len(data) == 1:
            return self.octet(data[0])
        half = len(data) // 2
        return self.node(half.bit_length()+2, self.bytes(data[:half]), self.bytes(data[half:]))

    def split(self, index, bit):
        b,l,h = self.nodes[index]
        assert b <= bit
        return (l,h) if b == bit else (index,index)

    @functools.cache
    def cardinality(self, index, bit):
        if index in (0, 1):
            return index << (bit+1)
        v,l,h = self.nodes[index]
        return (self.cardinality(l, v-1) + self.cardinality(h, v-1)) << (bit-v)


def classify(bitmap, root):
    # The mask lists retain original source priority. Here each active rule maintains
    # its original full mask, while the worker removes bits during DAG construction.
    def ordered(which):
        data = rows(BROAD/"data"/(which+"-patterns.csv"))
        return tuple((r["id"], int(r["mask"],16), int(r["value"],16)) for r in data) + (
                ("outside", 0, 0),)
    @functools.cache
    def visit(bit, node, dm, sb):
        remaining = (2 << bit) - 1 if bit >= 0 else 0
        if (dm[0][1] | sb[0][1]) & remaining == 0:
            key = (dm[0][0], sb[0][0])
            return {key: (1 << (bit+1), bitmap.cardinality(node, bit))}
        low, high = bitmap.split(node, bit)
        mask = 1 << bit
        def viable(rules, value):
            matched = []
            for rule in rules:
                if (rule[1] & mask) and bool(rule[2] & mask) != value:
                    continue
                matched.append(rule)
                if not (rule[1] & (mask-1)):
                    break
            return tuple(matched)
        acc = {}
        for value, successor in ((False,low), (True,high)):
            result = visit(bit-1, successor, viable(dm,value), viable(sb,value))
            for key, (n,yes) in result.items():
                old = acc.get(key,(0,0))
                acc[key] = old[0]+n, old[1]+yes
        return acc
    return visit(31, root, ordered("dm"), ordered("sb"))


def main(results):
    summary = json.loads((results/"summary.json").read_text())
    shards = rows(results/"shards.tsv","\t")
    assert [r["top_byte"] for r in shards] == [f"{i:02x}" for i in range(256)]
    bitmap = Bitmap()
    digest = hashlib.sha256()
    leaves = []
    with gzip.open(results/"acceptance.bin.gz", "rb") as f:
        for r in shards:
            block = f.read(1<<21)
            assert len(block) == 1<<21 and hashlib.sha256(block).hexdigest() == r["bitmap_sha256"]
            yes = int.from_bytes(block, "little").bit_count()
            assert (yes, (1<<24)-yes, 1<<24) == tuple(
                int(r[k]) for k in ("accepted","rejected","words"))
            digest.update(block)
            for k in range(0,len(block),4096):
                leaves.append(bitmap.bytes(block[k:k+4096]))
        assert not f.read(1)
    for bit in range(15,32):
        leaves = [bitmap.node(bit,l,h) for l,h in zip(leaves[::2],leaves[1::2])]
    root, = leaves
    assert digest.hexdigest() == summary["bitmap_sha256"]
    expected = classify(bitmap, root)
    observed = collections.defaultdict(lambda:[0,0])
    ast = collections.Counter()
    for row in rows(results/"counts.tsv", "\t"):
        k = (row["dm_outer"],row["sb_outer"])
        n = int(row["words"])
        observed[k][0] += n
        observed[k][1] += n if row["result"] != "none" else 0
        ast[row["result"]] += n
    assert expected == {k:tuple(v) for k,v in observed.items()}
    assert {k:n for k,(n,_) in expected.items()} == {
        (r["dm_outer"],r["sb_outer"]):int(r["words"]) for r in rows(BROAD/"data/dispatch-partition.csv")}
    assert expected == {(r["dm_outer"],r["sb_outer"]):(int(r["words"]),int(r["accepted"]))
                        for r in rows(results/"pairs.tsv","\t")
                        if int(r["words"]) == int(r["accepted"])+int(r["rejected"])}
    assert all(int(r["words"]) == ast[r["result"]] for r in rows(results/"ast.tsv","\t"))
    yes = bitmap.cardinality(root,31)
    assert sum(x for _,x in expected.values()) == yes == summary["accepted"]
    assert sum(n for n,_ in expected.values()) == 1<<32
    print(f"{yes} accepted words; {len(expected)} joint source-mask cells verified from bitmap; "
          f"{len(bitmap.nodes)-2} internal Boolean decision nodes; SHA-256 {digest.hexdigest()}")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("results", type=Path)
    main(p.parse_args().results)
