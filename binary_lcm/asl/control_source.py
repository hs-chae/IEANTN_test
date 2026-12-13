"""Ingest complete XML text nodes for the control-flow proofs. No ASL rewriting."""
import argparse
import hashlib
import json
from pathlib import Path
from xml.etree import ElementTree

FILES = {
    'shared_pseudocode.xml': ('conditionText', 'shared/functions/system/ConditionHolds', 'Library'),
    'b_cond.xml': ('branchText', 'aarch64/instrs/branch/conditional/cond', 'Operation'),
}


def generate(xml, out):
    lines = ['namespace BinaryLCM.ASL.Source']
    ledger = {}
    for file, (name, section, kind) in FILES.items():
        data = (xml / file).read_bytes()
        matches = [node.find('pstext') for node in ElementTree.fromstring(data).iter('ps')
                   if node.get('name') == section and node.get('secttype') == kind]
        if len(matches) != 1 or matches[0] is None:
            raise ValueError(f'{file}: expected exactly one {kind} text node for {section}')
        body = ''.join(matches[0].itertext())
        if not body.isascii():
            raise ValueError(f'{file}: expected ASCII ASL')
        lines.append(f'def {name} : String := {json.dumps(body)}')
        ledger[name] = dict(xml=file, section=section, kind=kind,
                            xml_sha256=hashlib.sha256(data).hexdigest(),
                            text_sha256=hashlib.sha256(body.encode()).hexdigest())
    out.mkdir(exist_ok=True, parents=True)
    (out / 'ControlSource.lean').write_text('\n'.join(lines + ['end BinaryLCM.ASL.Source', '']))
    shared = ElementTree.parse(xml / 'shared_pseudocode.xml')
    defs = ['namespace BinaryLCM.ASL.Source']
    for name, section in [('shiftText','aarch64/instrs/integer/shiftreg/ShiftReg'),
                          ('lslText','shared/functions/common/LSL')]:
        nodes = shared.findall(f".//ps[@name='{section}']/pstext")
        if len(nodes) != 1:
            raise ValueError(f'{section}: expected exactly one library body')
        defs.append(f'def {name} : String := {json.dumps("".join(nodes[0].itertext()))}')
    (out / 'ShiftSource.lean').write_text('\n'.join(defs + ['end BinaryLCM.ASL.Source','']))
    return ledger


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('xml', type=Path)
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    print(json.dumps(generate(args.xml, args.out), indent=2))
