#!/usr/bin/env python3
"""Reproduce the per-binding and per-site reviewer inventory from a replay source directory."""
import argparse
import csv
import json
import re
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ASL = HERE.parents[1] / 'asl'
# Group only where the named proof actually quantifies across the same procedures.
# Entries preserve signature-only external primitives as explicit boundaries.
GROUPS = [
    ("Align", "PlatformArithmetic.align_eq", "Align overloads; positive divisor/aligned finite access"),
    ("Extend", "PlatformArithmetic.extend_eq", "typed zero/sign extension; positive input width"),
    ("Min", "PlatformArithmetic.minimum_eq", "mathematical minimum on natural lengths"),
    ("CreateAccessDescriptor", "PlatformArithmetic.descriptor_projection", "abstract MPAM provider; observed access class independent of its value"),
    ("DecodeShift DecodeRegExtend ZeroExtend SignExtend", "StaticHelpers.call_eq", "Decode-local helper table; ordered enums, symbol lookup and width applicability"),
    ("UInt SInt", "ParserCertificates.official_uint;ParserCertificates.official_sint", "two's-complement/integer reading at arbitrary positive width; old caret denotes exponentiation"),
    ("AddWithCarry", "ArithmeticCorrespondence.official_dm64", "all 64-bit inputs, both carry inputs and all four NZCV results"),
    ("Int", "MultiplyMath.intCall_iff", "select signed or unsigned interpretation using the source Boolean"),
    ("RoundTowardsZero", "MultiplyMath.referenceRatio_eq", "exact integer division ratio for nonzero divisor"),
    ("RoundUp RoundDown", "MultiplyMath.ratio_iff", "signature-only primitives given mathematical ceiling/floor on reals"),
    ("IsZero Zeros", "ArithmeticSource.zero_source;ArithmeticMeaning.predicate_iff", "zero comparison/zero filling interpreted via the selected source and repetition primitive"),
    ("Replicate", "ArithmeticSource.zero_source;ArithmeticMeaning.repeatBit", "selected two-argument repetition overload is a primitive; its ordinary bitvector meaning is assumed"),
    ("HaveEL HasArchVersion HaveAnyAArch32 HighestELUsingAArch32 HaveAArch32EL ELStateUsingAArch32K ELStateUsingAArch32 ELUsingAArch32 UsingAArch32 S1TranslationRegime IsSecureBelowEL3 HavePACExt HaveMTEExt HaveNV2Ext HaveVirtHostExt",
     "PlatformConfiguration.cfgParsed;PlatformConfiguration.call_cache", "interpreted configuration control under the specified v8.0-A EL0/EL1 and fixed feature state"),
    ("AArch64.FullTranslate AArch64.TranslateAddress AArch64.CheckDebug AArch64.GenerateDebugExceptionsFrom AArch64.GenerateDebugExceptions AArch64.NoFault AArch64.CreateFaultRecord HasS2Translation EL2Enabled HaltOnBreakpointOrWatchpoint IsFault",
     "PlatformTranslation.VM.translate_result", "above FirstStageTranslate; selected debug controls, fault status and discarded metadata, no EL2"),
    ("X", "PlatformRegisters.readRegister64_eq;PlatformRegisters.writeRegister32_eq", "W/X reads/writes; zero register and write truncation/extension"),
    ("PC", "PlatformRegisters.readPC_eq", "PC backing state, read accessor"),
    ("BranchTo AArch64.BranchAddr AddrTop", "PlatformBranch.branchEvents_eq;PlatformBranch.addrTop_eq", "target address under no PAC or tagging; hint projected out"),
    ("Mem", "PlatformMemory.memWrite_eq", "aligned eight-byte normal store in single-PE memory"),
    ("AArch64.MemSingle", "PlatformMemory.fetch_eq;PlatformMemory.singleWrite_eq", "IFETCH/read and aligned store with physical memory port"),
    ("AArch64.CheckAlignment", "PlatformMemory.checkAlignment8_eq", "aligned output slots in supported mode"),
    ("BigEndian", "PlatformMemory.bigEndian_eq", "little-endian data accesses for selected system state"),
    ("ExtendReg", "PlatformStore.extendReg_ux3", "UXTX plus LSL 3 on STR register offset"),
    ("ConditionHolds", "Control.condition_agreement", "all sixteen conditions and sixteen NZCV inputs; parsed source table unique"),
    ("ShiftReg LSL", "ShiftZero.run_zero", "zero LSL count under source guard and X register read"),
]

def write_csv(path, rows):
    with path.open('w', newline='') as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)

def audit(source, destination):
    by_name = {symbol: (root, scope) for symbols, root, scope in GROUPS for symbol in symbols.split()}
    all_passages = json.loads((source/'source-closure.json').read_text())['passages']
    selected = {p['name']: p for p in all_passages if p['file'] == 'shared_pseudocode.xml'}
    assert len(selected) == 274 and len(all_passages)-len(selected) == 33
    linker = (source/'ASL/DecodeSharedBindings.lean').read_text().split('theorem resolves_official')[0]
    symbols = re.findall(r'XML\.sharedBody library "([^"]+)" = some ([^\n]+)', linker)
    assert len(symbols) == len(by_name) == 57
    helpers = []
    for path, value in symbols:
        key = path.split('/')[-1]
        body = selected[path]
        roots, scope = by_name[key]
        helpers.append(dict(xml_file=body['file'], xml_id=path, xml_byte_offset=body['offset'],
                            xml_byte_length=body['length'], text_sha256=body['text_sha256'],
                            linked_text=value.removesuffix(' ∧'), baseline_proof_modules_and_identifiers=roots,
                            observed_scope_and_external_ports=scope))
    old = list(csv.DictReader((ASL/'coverage.csv').open()))
    formal = json.loads((source/'decodes.json').read_text())
    assert len(old) == len(formal) == 41 and len({a['encoding'] for a in formal}) == 16
    assert len({a['word'] for a in formal}) == 38
    sites = []
    for i, (entry, raw) in enumerate(zip(old,formal)):
        page = raw['file']
        assert (entry['site'], entry['xml_page'], int(entry['little_endian_word'],0)) == (str(i), page, int(raw['word'],16))
        assert raw['fields'] == json.loads(entry['field_values'])
        scheme = ("multiply/divide source relation" if page in ('madd.xml','msub.xml','udiv.xml','umulh.xml')
                  else "platform memory-store" if i == 34 else "platform return" if i == 40 else "core evaluator")
        # Classify candidate contributions by the actual decoded form and its links.
        # This column is an inventory; proof graph and scoped rule proofs are separate.
        links = entry['direct_execute_helpers'].split()
        contributions = []
        if 'impl-shared.AddWithCarry.3' in links:
            contributions.append('Arithmetic.addWithCarry')
        if page.startswith('subs_'):
            contributions.append('Fields.writeNZCV')
        if page == 'orr_log_shift.xml':
            contributions.append('Orr.execute')
        if 'impl-shared.ConditionHolds.1' in links:
            contributions.append('condition')
        if page == 'cbz.xml':
            contributions.append('Fields.typedEqual')
        if scheme == 'multiply/divide source relation':
            contributions.append('Arithmetic.multiplyService')
        if page == 'udiv.xml':
            contributions.append('Arithmetic.referenceQuotient')
        sites.append(dict(site=i, pc=entry['pc'], word=entry['little_endian_word'], encoding=raw['encoding'],
                          xml_page=page, original_passages=" ".join(p['section'] for p in all_passages if p['file']==page),
                          decode=entry['source_decode_proof'], step=entry['step_proof'], reference_lane=scheme,
                          specific_successor_operations=' '.join(contributions),
                          scope_check="case result escapes arm" if page=='orr_log_shift.xml' else '',
                          bound_fields=entry['field_values'], xml_direct_helper_links=entry['direct_execute_helpers']))
    assert Counter(row['reference_lane'] for row in sites) == {'core evaluator':33,'multiply/divide source relation':6,'platform return':1,'platform memory-store':1}
    frequency = Counter(op for site in sites for op in site['specific_successor_operations'].split())
    assert frequency == {'Arithmetic.addWithCarry':13,'Fields.writeNZCV':9,'Orr.execute':4,
                         'condition':9,'Fields.typedEqual':3,'Arithmetic.multiplyService':6,
                         'Arithmetic.referenceQuotient':3}, frequency
    destination.mkdir(exist_ok=True, parents=True)
    write_csv(destination/'helpers.csv',helpers)
    write_csv(destination/'sites.csv',sites)

if __name__ == '__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source', type=Path, help='source directory produced by binary_lcm/asl/verify.py')
    ap.add_argument('--out', type=Path, default=HERE)
    opts=ap.parse_args()
    audit(opts.source,opts.out)
