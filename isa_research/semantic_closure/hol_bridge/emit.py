"""Untrusted elaboration aid. Lean checks the exact original serialized bytes."""
import sys
import json
from pathlib import Path

def read_type(words):
    tag = next(words)
    if tag == "B":
        return ".prop"
    if tag == "X":
        s = next(words)
        if not s.isalpha() or not s.isascii():
            raise ValueError("non-variable type")
        return f'(.atom "{s}")'
    if tag == "F":
        return f"(.arr {read_type(words)} {read_type(words)})"
    raise ValueError(tag)

def term(words, ctx):
    tag = next(words)
    if tag == "A":
        f = term(words, ctx)
        x = term(words, ctx)
        return f"(.app {f} {x})"
    if tag == "L":
        t = read_type(words)
        return f"(.lam {t} {term(words, ctx+1)})"
    if tag == "E":
        return f"(.eq {read_type(words)})"
    if tag == "V":
        idx = int(next(words))
        if not 0 <= idx < ctx:
            raise ValueError("unbound variable")
        return "(.var " + "(.tail " * idx + ".head" + ")" * idx + ")"
    raise ValueError(tag)

sig = {
    "move": ".arr (.arr A P) (.arr (.arr A P) (.arr (.arr A (.arr A (.arr B P))) (.arr (.arr A (.arr A (.arr A (.arr B C)))) (.arr C (.arr A (.arr A (.arr A (.arr B P))))))))",
    "ripple": ".arr (.arr A P) (.arr (.arr A P) (.arr (.arr A P) (.arr P (.arr A (.arr (.arr A A) (.arr (.arr A P) P))))))",
    "finish": ".arr (.arr A P) (.arr A (.arr B (.arr B P)))",
    "digit": ".arr P (.arr P (.arr P (.arr P (.arr P (.arr P (.arr P P))))))",
    "frame": ".arr A (.arr A (.arr B (.arr B P)))",
    "nop": ".arr (.atom \"STATE\") (.arr (.atom \"STATE\") P)",
    "bti": ".arr (.atom \"STATE\") (.arr (.atom \"STATE\") P)",
    "bus": ".arr (.arr I A) (.arr (.arr I B) (.arr (.arr A B) (.arr (.arr A B) P)))",
    "cell": ".arr A (.arr B (.arr (.arr A B) (.arr (.arr A B) P)))",
    "seq": ".arr (.arr B (.arr C P)) (.arr (.arr C (.arr A P)) (.arr B (.arr A P)))",
    "subsumed": ".arr (.arr A (.arr B P)) (.arr (.arr A (.arr B P)) P)",
}
def main():
    cert = Path(sys.argv[1])
    if "--tokens" in sys.argv:
        print("namespace HOLBridge")
        for line in cert.read_text().splitlines():
            key, *tokens = line.split()
            literals = ",".join(map(json.dumps, tokens))
            print(f"def {key}Tokens : List String := [{literals}]")
        print("end HOLBridge")
        return
    print("import Calculus\nimport Tokens\nset_option maxRecDepth 20000\nset_option maxHeartbeats 2000000\nnamespace HOLBridge")
    for n in "ABCI":
        print(f'private abbrev {n} := Ty.atom "{n}"')
    print("private abbrev P := Ty.prop")
    keys = []
    for line in cert.read_text().splitlines():
        words = iter(line.split())
        key = next(words)
        expr = term(words, 0)
        if next(words, None) is not None:
            raise ValueError("trailing token")
        keys.append(key)
        print(f"def {key} : Term [] ({sig[key]}) :=\n  {expr}")
    if keys != ["seq", "subsumed", "cell", "bus", "nop", "bti", "digit", "frame", "ripple", "finish", "move"]:
        raise ValueError("wrong root set")
    for key in keys:
        print(f"theorem {key}_checked : {key}.tokens = {key}Tokens := rfl")
    print("end HOLBridge")

if __name__ == "__main__":
    main()
