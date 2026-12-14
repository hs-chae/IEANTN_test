"""Emit typed terms and exact source literals. Both proof kernels check the result."""
import argparse
import json
from pathlib import Path

LEAF = {label: label.lower() for label in (
    "STEP AND IMP MOD WORD64 WORD8 WORD5 WORD128 SHFLANE ADD5 PLUS VAL IVAL IADD ISUB IMUL NMUL NDIV INTN "
    "PC GPRS VECS NZCV BYTES HISTORY RECORD PUT SUM INTEGER FRAME WORD32 VAL5 VAL32 IVAL32 NADD NPOW IDIV IPOW WIDEN NARROW INTEGER32 IFZRWORD IFZRREGS RX4 RX0 RX11 DIVIDES SHL ZX3 VAL3 LIMB PAIR STORE LOAD CONS BUS8 MOVE BUS4 ZX2 VAL2 GUARDED VAL12 ZX12 ZX8D ZX16D SX8W SX8D SX16W SX16D LOW8D LOW16D READ8MAP READ16MAP WRITE8MAP WRITE16MAP").split()}
LEAF.update(PUTV="putv", LOW64V="low64v", ZX64V="zx64v", READ64MAP="read64map", READ128MAP="read128map",
            WRITE64MAP="write64map", WRITE128MAP="write128map", SX32W="sx32w", VAL9="val9", SX9="sx9", FALSE="falseP", AND32="and32")
TYPE = dict(P="P", STATE="St", W64="W", W32="D", W128="V", W5="I", W8="Byte", W4="F",
            W16="Half", W12="Imm", W9="Disp9", INT="Z", NAT="N", HIST="H", W3="Lane", W2="Lane4", EVENT="Ev", ADDRSIZE="Pair")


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


def split_full(term):
    quantifiers = []
    body = term
    while body[0] == "app" and body[1][:2] == ("typed", "all"):
        domain = body[1][2]
        assert body[2][:2] == ("lam",domain)
        quantifiers.append(domain)
        body = body[2][2]
    assert quantifiers[-2:] == ["St","St"]
    assert all(t == "I" for t in quantifiers[:-2]) or quantifiers[:-2] in (["I", "Imm", "I"], ["I", "Disp9", "I"], ["I", "I", "Lane4", "I"], ["D"])
    assert body[0] == "app" and body[1][:2] == ("app", ("op","imp"))
    assert body[2][0] == "app" and body[2][1] == (
        "app", ("typed","eq","P"), ("app",("app",("op","step"),("V",1)),("V",0)))
    return quantifiers,body[1][2],body[2][2]


def emit(cert, literals, token_module):
    print("namespace HOLBridge.Physical" if literals else
          f"import PhysicalLanguage\nimport {token_module}\nset_option maxRecDepth 64000\n"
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
        domains, guard, action = split_full(term)
        fields = len(domains)-2
        if fields not in (0,1,3,4):
            raise ValueError(f"unexpected {fields} data fields")
        binders = " ".join(["n","m","d","a"][:fields]+["s","t"])
        print(f"def {name} : Expr [] P :=\n  {render(term)}")
        for suffix, part in (("Guard",guard),("Outcome",action)):
            for domain in reversed(domains):
                part=("lam",domain,part)
            print(f"def {name}{suffix} : Expr [] (" + " ⇒ₚ ".join(domains+["P"]) + ") :=\n  " + render(part))
        print(f'theorem {name}_literal : {name}.tokens={name}Tokens := rfl')
        gd=f"interpret {name}Guard R {binders}"
        oc=f"interpret {name}Outcome R {binders}"
        print(f'theorem {name}_structure (R : State → State → Prop) : interpret {name} R ↔\n'
              f'    ∀ {binders}, {gd} → (R s t ↔ {oc}) := by\n'
              f'  change (∀ {binders}, {gd} → (R s t = {oc})) ↔ _\n'
              f'  exact ⟨fun h {binders} e => (h {binders} e).to_iff, fun h {binders} e => propext (h {binders} e)⟩')
    print("end HOLBridge.Physical")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--tokens", action="store_true")
    parser.add_argument("--family", action="store_true")
    parser.add_argument("--memory", action="store_true")
    parser.add_argument("--memory-family", action="store_true")
    parser.add_argument("--immediate", action="store_true")
    parser.add_argument("--narrow", action="store_true")
    parser.add_argument("--outside-memory", action="store_true")
    parser.add_argument("--token-module", help="module containing the exact source literals")
    args = parser.parse_args()
    module = "PhysicalTokens"
    if args.outside_memory:
        module = "MemoryOutsideTokens"
    elif args.narrow:
        module = "NarrowMemoryFormulaTokens"
    elif args.immediate:
        module = "ImmMemoryFormulaTokens"
    elif args.memory_family:
        module = "RegMemoryFormulaTokens"
    elif args.memory:
        module = "MemoryFormulaTokens"
    elif args.family:
        module = "MultiplyFormulaTokens"
    emit(args.certificate, args.tokens, args.token_module or module)
