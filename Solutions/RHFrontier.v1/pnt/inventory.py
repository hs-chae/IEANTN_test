#!/usr/bin/env python3
"""Census the complete pinned node registry before mathematical scope review.

Tags are triage signals, never an audit inclusion rule or proof acceptance.
The historical node-id substring filter produces a broad registry census, not semantic research coverage; exact owner exclusions are reconciled separately.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

import yaml


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def code_only(text):
    """Erase nested comments and strings, preserving character and line offsets."""
    out = list(text)
    i, depth, string = 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                out[i:i + 2] = "  "
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out[i:i + 2] = "  "
                i += 2
            else:
                if text[i] != "\n":
                    out[i] = " "
                i += 1
        elif string:
            if text[i] == "\\" and i + 1 < len(text):
                out[i:i + 2] = "  "
                i += 2
            else:
                string = text[i] != '"'
                if text[i] != "\n":
                    out[i] = " "
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out[i:i + 2] = "  "
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            out[i:end] = " " * (end - i)
            i = end
        elif text[i] == '"':
            string = True
            out[i] = " "
            i += 1
        else:
            i += 1
    require(depth == 0 and not string, "Unterminated Lean comment/string")
    return "".join(out)


DECL = re.compile(
    r"(?m)^(?:(?:noncomputable|private|protected|unsafe)\s+)*"
    r"(?:def|theorem|lemma|abbrev|opaque)\s+([^\s(:{]+)"
)
SIGNALS = {
    "theta": [r"Chebyshev\.theta\b", r"\btheta\b", "θ", "ϑ"],
    "psi": [r"Chebyshev\.psi\b", r"\bpsi\b", "ψ"],
    "ordinary_pi": [r"\bprimeCounting\b", "Eπ"],
    "li": [r"\bli\b", r"\bLi\b"],
    "prime_power": [r"riemannPrimeCounting", r"primePower", r"prime_power"],
    "zero_count": [r"zetaN", r"rvmMain", r"ZeroCount", r"zero_count"],
    "zero_sum": [r"zeroSum", r"zeroAverage", r"zeroPacket", r"spectralTerm"],
    "prime_index": [r"nthPrime", r"nth_prime", r"PrimeQuantile", r"primeIndex"],
    "weighted_chebyshev": [r"vonMangoldt", r"mangoldt", "Λ"],
}


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--repository", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--source-receipt", type=Path)
    args = parser.parse_args()
    root = args.repository.resolve(strict=True)
    require(not args.out.exists(), "Fresh census output required")
    receipt_identity = None
    if args.source_receipt is None:
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    else:
        receipt = json.loads(args.source_receipt.read_text())
        require(receipt.get("status") ==
                "PASS_EXACT_LIVE_CANONICAL_SOURCE_SNAPSHOT_FOR_COMPARISON_NOT_MERGED",
                "Unsupported immutable source receipt")
        require(Path(receipt["source_root"]).resolve(strict=True) == root, "Source root mismatch")
        head = receipt["commit"]
        require(re.fullmatch(r"[0-9a-f]{40}", head) is not None, "Invalid pinned commit")
        seen_receipt_paths = set()
        for entry in receipt["files"]:
            relative = Path(entry["file"])
            require(not relative.is_absolute() and ".." not in relative.parts,
                    "Unsafe source receipt path")
            require(str(relative) not in seen_receipt_paths, "Duplicate source receipt path")
            seen_receipt_paths.add(str(relative))
            source = root / relative
            require(source.is_file() and digest(source) == entry["sha256"],
                    "Source receipt hash mismatch: " + str(relative))
        actual_paths = {str(p.relative_to(root)) for p in root.rglob("*") if p.is_file()}
        require(actual_paths == seen_receipt_paths, "Source receipt file population mismatch")
        receipt_identity = {"file": str(args.source_receipt.resolve()),
                            "sha256": digest(args.source_receipt)}
    records, excluded, modules = [], [], []
    for metadata in sorted((root / "IEANTN/Nodes").glob("*/v*/formalization.yaml")):
        config = yaml.safe_load(metadata.read_text())
        node = config["node"]["id"]
        source = metadata.parent / "Conclusions.lean"
        text = source.read_text()
        clean = code_only(text)
        declarations = list(DECL.finditer(clean))
        starts = {match.group(1): match for match in declarations}
        require(len(starts) == len(declarations),
                "Ambiguous repeated short name requires namespace-aware resolution: " + node)
        conclusions = config.get("conclusions", [])
        require(isinstance(conclusions, list), "Unexpected registry conclusion schema")
        modules.append({"node": node, "file": str(source.relative_to(root)),
                        "sha256": digest(source), "registered_conclusions": len(conclusions)})
        for item in conclusions:
            name = item["declaration"]
            short = name.rsplit(".", 1)[-1]
            require(short in starts, "Registered declaration absent: " + name)
            match = starts[short]
            next_start = min((m.start() for m in declarations if m.start() > match.start()),
                             default=len(text))
            statement = clean[match.start():next_start]
            tags = [tag for tag, patterns in SIGNALS.items()
                    if any(re.search(pattern, statement + "\n" + node) for pattern in patterns)]
            row = {
                "file": str(source.relative_to(root)),
                "line": text[:match.start()].count("\n") + 1,
                "declaration": name,
                "node": node,
                "conclusion_id": item["id"],
                "source_file_sha256": digest(source),
                "declaration_text": text[match.start():next_start],
                "metadata_file": str(metadata.relative_to(root)),
                "metadata_sha256": digest(metadata),
                "declared_imports": item.get("imports", []),
                "source_records": config.get("sources", []),
                "justifications": item.get("justifications", []),
                "triage_signals": tags,
                "scope_review": "pending_manual_contract_classification",
                "source_math_audit": "pending_primary_source_and_contract_review",
                "actual_proof_value_consumers": "pending_compiler_dependency_audit",
            }
            (excluded if "ramanujan" in node.lower() else records).append(row)
    identities = [(r["file"], r["line"], r["declaration"]) for r in records]
    require(len(identities) == len(set(identities)), "Written source identity collapsed")
    by_id = {(r["node"], r["conclusion_id"]): r for r in records}
    for row in records:
        row["declared_registry_consumers"] = []
    for row in records:
        for edge in row["declared_imports"]:
            target = by_id.get((edge["node"], edge["conclusion"]))
            if target is not None:
                target["declared_registry_consumers"].append(
                    {"file": row["file"], "line": row["line"],
                     "declaration": row["declaration"]})
    output = {
        "status": "FULL_REGISTERED_NODE_CENSUS_NOT_SOURCE_AUDIT_ACCEPTANCE",
        "pinned_commit": head,
        "immutable_source_receipt": receipt_identity,
        "selection_rule_author": "frontier_pnt at owner/root request",
        "requested_universe": "Broad registered-conclusion census after the historical node-id substring filter; before semantic eligibility and exact "
                              "theta/psi/pi/zero/prime-power/consumer contract classification",
        "inclusion_rule": "Every conclusion in every current IEANTN/Nodes/*/v*/formalization.yaml",
        "exclusion_rule": 'Historical mechanical filter: excluded iff "ramanujan" in node_id.lower(); semantic inequality exclusions require the separate exact written-identity scope ledger',
        "triage_is_not_scope_or_source_provenance": True,
        "registry_consumers_are_not_proof_value_consumers": True,
        "registered_modules": modules,
        "rows": records,
        "excluded_ramanujan_rows": excluded,
        "counts": {"modules": len(modules), "included_rows": len(records),
                   "excluded_ramanujan_rows": len(excluded),
                   "rows_with_triage_signal": sum(bool(r["triage_signals"]) for r in records)},
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(output, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(output["counts"], sort_keys=True))


if __name__ == "__main__":
    main()
