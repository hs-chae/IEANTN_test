"""Inventory the pinned s2n-bignum decoder, without evaluating its semantics.

The patterns and rules referenced in the resulting metadata are copyright Amazon,
licensed Apache-2.0 OR ISC OR MIT-0.  See s2n-bignum's LICENSE and NOTICE.
"""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

S2N = "aa59eba476b9f08fd1f09b6db5ede656f2f48eb0"
HERE = Path(__file__).resolve().parent
ARM = re.compile(r"\barm_[a-zA-Z][a-zA-Z_0-9]*\b")
PATTERN = re.compile(r"^ *\| *\[([^\]]+)\] *->", re.M)


def sha(value):
    return hashlib.sha256(value.encode()).hexdigest()


def source_index(checkout):
    actual = subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"], text=True).strip()
    if actual != S2N:
        raise ValueError(f"Unexpected s2n-bignum revision {actual}")
    def read(name):
        name = f"arm/proofs/{name}.ml"
        raw = subprocess.check_output(["git", "-C", checkout, "show", f"{S2N}:{name}"])
        if raw != (checkout / name).read_bytes():
            raise ValueError(f"Modified file {name}")
        return raw.decode()
    decoder, instruction = read("decode"), read("instruction")
    blockstart = decoder.index("let decode = new_definition")
    end = decoder.index("  | _ -> NONE`;;", blockstart)
    body = decoder[blockstart:end]
    def lines(offset):
        return decoder.count("\n", 0, offset) + 1
    # 'arm_' wrappers in decode.ml often select an instruction by size or opcode.
    helpers = {}
    for m in re.finditer(r"^let (\w+) = (?:new_definition|define)\b(.*?)`;;", decoder[:blockstart], re.M | re.S):
        helpers[m[1]] = (m[2], lines(m.start()))
    definitions = {}
    for m in re.finditer(r"^let (arm_\w+) = (?:new_definition|define)\s*`(.*?)`;;", instruction, re.M | re.S):
        definitions[m[1]] = {"line": instruction.count("\n", 0, m.start()) + 1,
                             "source_sha256": sha(m[0]),
                             "mentions": sorted(set(ARM.findall(m[2])) - {m[1]}),
                             "may_assign_entire_state": "ASSIGNS entirety" in m[2]}
    rows = []
    patterns = list(PATTERN.finditer(body))
    for i, match in enumerate(patterns):
        start = blockstart + match.start()
        stop = blockstart + patterns[i+1].start() if i + 1 < len(patterns) else end
        # HOL uses single-line comments within backtick quotations.
        rule = re.sub(r"//[^\n]*", "", decoder[blockstart + match.end():stop]).strip()
        mask = value = width = 0
        fields = []
        for part in match[1].split(";"):
            name, _, size = part.strip().partition(":")
            size = int(size or 1)
            width += size
            mask <<= size
            value <<= size
            if name[0].isdigit():
                val = int(name, 0)
                assert val < 1 << size
                mask |= (1 << size) - 1
                value |= val
            else:
                fields.append({"name": name, "lsb":32 - width, "width":size})
        if width != 32:
            raise ValueError(f"Non-word pattern at {lines(start)}")
        names = set(ARM.findall(rule))
        used_helpers = names.intersection(helpers)
        for name in used_helpers:
            names.update(ARM.findall(helpers[name][0]))
        instructions = names.intersection(definitions)
        if names - used_helpers - instructions:
            raise ValueError(f"Unaccounted symbols {names - used_helpers - instructions}")
        rows.append({"index":i+1, "first_line":lines(start), "until_line_exclusive":lines(stop),
            "pattern":" ".join(match[1].split()), "mask":f"{mask:08x}", "value":f"{value:08x}",
            "fields":fields, "rule":rule, "helpers":{h:helpers[h][1] for h in sorted(used_helpers)},
            "action_candidates": sorted(instructions)})
    used = {action for row in rows for action in row['action_candidates']}
    for name, meta in definitions.items():
        meta["direct_decoder_target"] = name in used
    return {"s2n_commit":S2N, "decode_ml_sha256":sha(decoder), "instruction_ml_sha256":sha(instruction),
            "fallback":{"line":lines(end), "result":"NONE"}, "decoder_branches":rows, "instruction_definitions":definitions}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    args = parser.parse_args()
    data = source_index(args.checkout)
    (HERE / "inventory.json").write_text(json.dumps(data, indent=2)+"\n")
    print(f"{len(data['decoder_branches'])} patterns and fallback; {len(data['instruction_definitions'])} instruction definitions")
