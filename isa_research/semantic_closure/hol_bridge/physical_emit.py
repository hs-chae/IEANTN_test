"""Emit typed terms and exact source literals. Both proof kernels check the result."""
import argparse
import json
from pathlib import Path

LEAF = {label: label.lower() for label in (
    "STEP AND IMP MOD WORD64 WORD8 WORD5 PLUS VAL IVAL IADD ISUB IMUL NMUL NDIV INTN "
    "PC GPRS VECS NZCV BYTES HISTORY RECORD PUT SUM INTEGER FRAME").split()}
TYPE = dict(P="P", STATE="St", W64="W", W128="V", W5="I", W8="Byte", W4="F",
            INT="Z", NAT="N", HIST="H")


def dtype(tokens):
    tag = next(tokens)
    if tag == "F":
        return f"({dtype(tokens)} ⇒ₚ {dtype(tokens)})"
    return TYPE[tag]


def parse(tokens):
    tag = next(tokens)
    if tag == "A":
        return "app", parse(tokens), parse(tokens)
    if tag == "L":
        return "lam", dtype(tokens), parse(tokens)
    if tag in {"E", "X", "Q"}:
        return "typed", {"E": "eq", "X": "ex", "Q": "all"}[tag], dtype(tokens)
    if tag in {"N","V"}:
        return tag, int(next(tokens))
    if tag == "C":
        return "op", LEAF[next(tokens)]
    raise ValueError(tag)


def render(node, depth=0):
    tag, *parts = node
    if tag == "app":
        return f"(.app {render(parts[0], depth)} {render(parts[1], depth)})"
    if tag == "lam":
        return f"(.lam {parts[0]} {render(parts[1], depth+1)})"
    if tag == "typed":
        return f"(.atom (.{parts[0]} {parts[1]}))"
    if tag == "V":
        i, = parts
        if not 0 <= i < depth:
            raise ValueError("unbound source variable")
        return "(.var " + "(.tail " * i + ".head" + ")" * (i+1)
    if tag == "N":
        return f"(.atom (.nat {parts[0]}))"
    if tag == "op":
        return f"(.atom .{parts[0]})"
    raise ValueError(tag)


def unwrap_binder(term):
    assert term[:2] == ("app", ("typed", "all", "St"))
    assert term[2][:2] == ("lam", "St")
    return term[2][2]


def split_full(term):
    body = unwrap_binder(unwrap_binder(term))
    assert body[0] == "app" and body[1][:2] == ("app", ("op","imp"))
    assert body[2][0] == "app" and body[2][1] == (
        "app", ("typed","eq","P"), ("app",("app",("op","step"),("V",1)),("V",0)))
    return body[1][2], body[2][2]


def emit(cert, literals):
    print("namespace HOLBridge.Physical" if literals else
          "import PhysicalLanguage\nimport PhysicalTokens\nset_option maxRecDepth 64000\n"
          "set_option maxHeartbeats 10000000\nnamespace HOLBridge.Physical")
    for row in cert.read_text().splitlines():
        name, text = row.split(" ",1)
        if literals:
            print(f"def {name}Tokens : List String := [" + ",".join(map(json.dumps,text.split())) + "]")
            continue
        tokens = iter(text.split())
        term = parse(tokens)
        if next(tokens,None) is not None:
            raise ValueError("trailing input")
        guard, action = split_full(term)
        print(f"def {name} : Expr [] P :=\n  {render(term)}")
        for suffix, part in (("Guard",guard),("Outcome",action)):
            print(f"def {name}{suffix} : Expr [] (St ⇒ₚ St ⇒ₚ P) :=\n  " +
                  render(("lam","St",("lam","St",part))))
        print(f'theorem {name}_literal : {name}.tokens={name}Tokens := rfl')
        print(f'theorem {name}_structure (R : State → State → Prop) : interpret {name} R ↔\n'
              f'    ∀ s t, interpret {name}Guard R s t → (R s t ↔ interpret {name}Outcome R s t) := by\n'
              f'  change (∀ s t, interpret {name}Guard R s t → (R s t = interpret {name}Outcome R s t)) ↔ _\n'
              '  exact ⟨fun h s t e => (h s t e).to_iff, fun h s t e => propext (h s t e)⟩')
    print("end HOLBridge.Physical")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--tokens", action="store_true")
    args = parser.parse_args()
    emit(args.certificate, args.tokens)
