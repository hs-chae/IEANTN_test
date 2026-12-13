"""Summarize coverage of the original native gate per literal pattern arm."""
import argparse
import csv
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("base", type=Path)
parser.add_argument("supplement", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
arms = json.loads((HERE / "inventory.json").read_text())["decoder_branches"]
def read(path):
    with path.open() as f:
        return list(csv.DictReader(f,delimiter="\t"))
rows = read(args.base) + read(args.supplement)
result = []
for arm in arms:
    mask, value = (int(arm[k], 16) for k in ("mask","value"))
    inside = [row for row in rows if int(row["word"],16) & mask == value]
    options = {}
    for row in inside:
        if row["status"] == "accepted":
            options.setdefault(row["action_or_error"].split()[0], row["word"])
    apparent = set(arm["action_candidates"])
    impossible = []
    if arm["index"] == 5:
        impossible = sorted({"arm_BIC","arm_BICS","arm_EON","arm_ORN"})
        assert "arm_logop opc F" in arm["rule"]
    result.append({"arm":arm["index"],"first_line":arm["first_line"],
        "observed_raw_words": len({r["word"] for r in inside}), "witness_by_action": options,
        "fixed_false_inversion_rules_out": impossible, "open":sorted(apparent-set(options)-set(impossible))})
args.output.write_text(json.dumps(result,indent=2)+"\n")
print(len(result),sum(bool(r["witness_by_action"]) for r in result),
      sum(len(r["witness_by_action"]) for r in result), sum(len(r["open"]) for r in result))
