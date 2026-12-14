"""Validate both entire original PC-relative literal memory rows."""
import json
from pathlib import Path

from memory_partition_rows import digest
from prefetch_rows import original_outside_cubes

HERE = Path(__file__).resolve().parent
MASK = 0x3f000000
ROWS = {'dm.720': 0x18000000, 'dm.732': 0x1c000000}
OUTSIDE = {'G6.pair.'+k+'.outside' for k in ROWS}
KEYS = OUTSIDE | {f'G6.{k}.{MASK:08x}.{v:08x}' for k,v in ROWS.items()}
RECORD = 'evidence/literal-memory.json'
NATIVE = 'hol_bridge/replay-8ef8cfb7.json'
CERT = 'hol_bridge/literal-memory-formulas.cert'
LEAN = 'evidence/literal-memory-lean.txt'
HOL = 'evidence/native-literal-memory.txt'


def receipt(spec):
    native = json.loads((HERE/NATIVE).read_text())
    cert = HERE/CERT
    if native['kernels'] != ['lean','hol'] or any(native['revisions'][k] != spec['original_revisions'][name]
        for k, name in [('dm','arm64_semantics'),('sb','s2n_bignum'),('hol','hol_light')]):
        raise ValueError('incorrect original PC-relative literal sources or kernels')
    if (native['literal_memory_formulas_sha256'] != digest(cert) or cert.read_bytes() != (HERE/HOL).read_bytes()
            or [line.split()[0] for line in cert.read_text().splitlines()] != ['literalMem']):
        raise ValueError('original PC-relative literal formula changed')
    files = [NATIVE,CERT,LEAN,HOL,'OriginalClosure/LiteralMemoryAudit.lean'] + ['hol_bridge/'+f for f in (
        'LiteralMemory.ml','LiteralMemoryTokens.lean','LiteralMemoryTerms.lean','LiteralMemoryDecode.lean',
        'LiteralMemoryComparison.lean','LiteralMemoryDataTrace.lean','RegMemoryDataTrace.lean','RegMemoryPath.lean',
        'PhysicalLanguage.lean','PhysicalFormula.ml','physical_emit.py','StatePorts.lean',
        'RegMemoryDispatch.lean','FamilyAction.lean','FamilyDecode.lean')]
    return {'obligations':sorted(KEYS), 'original_revisions':spec['original_revisions'],
            'pair_words':original_outside_cubes(ROWS, MASK), 'native_roots':['literalMem'],
            'raw_words':134217728, 'linux_reserved':16777216, 'linux_prefetch':16777216, 'linux_load':100663296,
            'sha256':{f:digest(HERE/f) for f in files}, 'replay':'python3 isa_research/semantic_closure/verify.py --replay'}


def replayed(out):
    if (out/'OriginalClosure.LiteralMemoryAudit.log').read_bytes() != (HERE/LEAN).read_bytes() or (
        out/'original-kernels/literal-memory-formulas.cert').read_bytes() != (HERE/HOL).read_bytes():
        raise ValueError('exact original PC-relative literal proofs changed')


def validate(spec,row):
    key = row['id']
    status = 'PROVED_UNSUPPORTED' if key in OUTSIDE else 'PROVED_DISCREPANCY'
    if key not in KEYS or row['status'] != status or row['evidence'] != RECORD:
        raise ValueError('incorrect PC-relative literal obligation '+key)
    if receipt(spec) != json.loads((HERE/RECORD).read_text()):
        raise ValueError('original PC-relative literal receipt changed')
