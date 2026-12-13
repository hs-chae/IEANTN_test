"""Select supplemental raw witnesses for decoder arms' unobserved action alternatives."""
import csv
import json
import random
from pathlib import Path

HERE = Path(__file__).resolve().parent
inventory = json.loads((HERE / "inventory.json").read_text())
with (HERE / "probes.tsv").open() as source:
    base = list(csv.DictReader(source, delimiter="\t"))
proposals = {}
for branch in inventory["decoder_branches"]:
    mask, value = (int(branch[k],16) for k in ["mask","value"])
    observed = {r["action_or_error"].split()[0] for r in base if r["status"] == "accepted"
                and int(r["word"],16) & mask == value}
    missing = set(branch["action_candidates"]) - observed
    if not missing:
        continue
    # The logop helper for logical-immediate is called with the inversion
    # parameter false, making its four inverted alternatives unreachable.
    if branch["index"] == 5:
        assert missing == {"arm_BIC","arm_BICS","arm_EON","arm_ORN"}
        continue
    rng = random.Random(20261213 + branch["index"])
    for _ in range(48):
        word = value | (rng.getrandbits(32) & ~mask)
        proposals[word] = branch["index"]
    # Probe every q, immh, cmode combination on the three immediate SIMD
    # groups. The inner guards admit only a few of these encodings.
    controls = [f for f in branch["fields"] if f["name"] in {"q","immh","cmode"}]
    if any(f["name"] == "cmode" for f in controls):
        import itertools
        for combination in itertools.product(*(range(1 << f["width"]) for f in controls)):
            word = value
            for f,val in zip(controls,combination):
                word |= val << f["lsb"]
            proposals[word] = branch["index"]
with (HERE / "supplement.tsv").open("w") as out:
    out.write("word\tbranch\n")
    for word,arm in sorted(proposals.items()):
        out.write(f"{word:08x}\t{arm}\n")
