"""Hash the official Arm source forms inspected for this normal-execution slice."""
import argparse,hashlib,tarfile,xml.etree.ElementTree as ET
from pathlib import Path
parser=argparse.ArgumentParser();parser.add_argument("archive");args=parser.parse_args()
forms="""adrp adr ldr_imm_fpsimd stp_fpsimd movz movk movn str_imm_gen ret
fadd_float fsub_float fmul_float fdiv_float fcmpe_float fcsel_float fmov_float_imm
fmov_float_gen fmov_float movi_advsimd b_cond b_uncond bl add_addsub_imm sub_addsub_imm
subs_addsub_imm subs_addsub_shift add_addsub_shift madd ubfm orr_log_shift and_log_imm
ldr_imm_gen ldr_reg_fpsimd str_imm_fpsimd str_reg_fpsimd stur_fpsimd stp_gen ldp_gen ldp_fpsimd
fadd_advsimd fmul_advsimd_vec ld1_advsimd_sngl ld2_advsimd_mult st2_advsimd_mult
dup_advsimd_gen nop""".split()
with tarfile.open(args.archive) as t:
    rows=["form\tsha256\tencoding_count"]
    for n in forms:
        raw=t.extractfile('./ISA_A64_xml_v86A-2019-12/'+n+'.xml').read()
        root=ET.fromstring(raw)
        operations=[''.join(p.itertext()).strip() for p in root.findall('.//ps')]
        assert operations and operations[-1]
        rows.append(f"{n}\t{hashlib.sha256(raw).hexdigest()}\t{len(root.findall('.//encoding'))}")
Path("audit/arm-forms.tsv").write_text("\n".join(rows)+"\n")
