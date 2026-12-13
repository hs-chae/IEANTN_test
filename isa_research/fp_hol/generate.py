"""Render the HOL literals from the linked ELF and the numerical reference."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "fp" / "tools"))
from elf import ELF

INPUT = HERE.parent / "fp" / "inputs"
CODE, DATA, OUT = 0x400088, 0x420000, 0x440000
AND = " /\\"


def conjuncts(lines, indent):
    return (AND + "\n" + " " * indent).join(lines)


def reads(size, base, words):
    return conjuncts((f"read (memory :> bytes{8 * size} (word 0x{base + size * i:x})) "
                      f"s = word 0x{v:x}" for i, v in enumerate(words)), 3)


def chunks(raw, size):
    return [int.from_bytes(raw[i:i + size], "little") for i in range(0, len(raw), size)]


def byte_definition(name, raw):
    body = ";".join(map(str, raw))
    return f'let {name} = define_word_list "{name}" (term_of_array [|{body}|]);;\n'


def render():
    elf = ELF(INPUT / "fftw-output.elf")
    pc, size = elf.symbols["fftw_output"]
    section = elf.sections[elf.names.index(".constants")]
    if (pc, size, section[3], section[5]) != (CODE, 104, DATA, 128):
        raise ValueError("Unexpected linked sections or symbol")
    code = elf.bytes(pc, size)
    raw = elf.bytes(DATA, section[5])
    reference = [int(row.split()[-1], 16)
                 for row in (INPUT / "fftw-fixed-native.txt").read_text().splitlines()]
    if len(reference) != 17:
        raise ValueError("Expected seventeen reference coefficients")
    pairs = [(reference[i + 1], reference[i]) for i in range(0, 16, 2)]
    files = {"images.ml": byte_definition("fp_fft_mc", code) + byte_definition("fp_fft_ro", raw)}
    bank = conjuncts((f"read (memory :> bytes64 (word (b + {8 * i}))) s = word 0x{x:x}"
                      for i, x in enumerate(chunks(raw, 8))), 2)
    files["fft_data.ml"] = f"""let fp_fft_data64 = prove
 (`!b s. bytes_loaded s (word(b + 0)) fp_fft_ro <=>
  {bank}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fp_fft_ro] THEN
  CONV_TAC(LAND_CONV DATA64_CONV) THEN REWRITE_TAC[bytes_loaded_nil]);;
"""
    # The generic-PC stepping tactic requires the page relocations at each ADRP.
    guards = []
    for offset in (0, 8, 16, 24, 36, 44, 56, 64):
        address = "pc" if offset == 0 else f"(pc + {offset})"
        guards.append(f"word_add (word_and (word {address}) (word 0xfffffffffffff000)) "
                      "(word 131072) = (word 0x420000:int64)")
    guards.extend(f"nonoverlapping (word pc:int64,104) (word {OUT + 16 * i},{16 if i < 8 else 8})"
                  for i in range(9))
    guards.append("nonoverlapping (word pc:int64,104) (word 0x440000,136)")
    output128 = conjuncts([reads(16, OUT, [lo + (hi << 64) for hi, lo in pairs]),
                            reads(8, OUT + 128, reference[-1:])], 3)
    frame = ("MAYCHANGE [PC;X8] ,, MAYCHANGE [Q0;Q1;Q2] ,, "
             "MAYCHANGE [memory :> bytes(word 0x440000,136)] ,, MAYCHANGE [events]")
    files["fft_goal.ml"] = f"""let fp_fft_ex = ARM_MK_EXEC_RULE fp_fft_mc;;
let fp_fft_goal =
 `!pc (lr:int64). {conjuncts(guards, 4)} ==>
    ensures_n arm
    (\\s. aligned_bytes_loaded s (word pc) fp_fft_mc /\\ read PC s = word pc /\\
        read X0 s = word 0x440000 /\\ read X30 s = lr /\\
        {reads(16, DATA, chunks(raw, 16))})
    (\\s. read PC s = lr /\\ {output128})
    (MAYCHANGE [PC;X8] ,, MAYCHANGE [Q0;Q1;Q2] ,,
     MAYCHANGE [memory :> bytes(word 0x440000,136)] ,, MAYCHANGE [events]) (\\s. 26)`;;
"""
    files["public_goal.ml"] = f"""let fp_public_goal =
 `!lr:int64. ensures_n arm
   (\\s. aligned_bytes_loaded s (word 0x400088) fp_fft_mc /\\
       read PC s = word 0x400088 /\\ read X0 s = word 0x440000 /\\ read X30 s = lr /\\
       bytes_loaded s (word 0x420000) fp_fft_ro)
   (\\s. read PC s = lr /\\
   {reads(8, OUT, reference)})
   ({frame}) (\\s. 26)`;;
"""
    pair_terms = ";\n".join(f" (`word 0x{hi:x}:int64`,`word 0x{lo:x}:int64`)" for hi, lo in pairs)
    files["halves.ml"] = f"let fp_pairs = [\n{pair_terms}];;\n"
    return files


def check_rendered():
    for name, data in render().items():
        if (HERE / name).read_text() != data:
            raise ValueError(f"{name} differs from the pinned ELF/reference rendering")


if __name__ == "__main__":
    check_rendered()
