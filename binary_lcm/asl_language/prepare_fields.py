"""Select the two named ASLRef source functions for the NZCV record update."""
import argparse
import json
from pathlib import Path
import re
import subprocess

PIN='6ec92b062e4fccd1e38317fe87ac90fc92fdab6b'

def generate(root,out):
    source=subprocess.check_output(['git','-C',root,'show',PIN+':asllib/doc/asl.spec'],text=True)
    lines=['namespace BinaryLCM.LanguageReference.FieldInput']
    for kind,symbol,name in [('typing','fold_bitvector_fields','width'),('semantics','assign_bitvector_fields','write')]:
        marker=f'{kind} function {symbol}('
        if source.count(marker)!=1:
            raise ValueError(symbol)
        section=source.split(marker)[1].split('\n;\n',1)[0]
        start=section.index('  case empty {')
        lines.append(f'def {name}Source : String := '+json.dumps(section[start:]))
    out.write_text('\n'.join(lines+['end BinaryLCM.LanguageReference.FieldInput','']))

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--herd',required=True,type=Path)
    a.add_argument('--out',required=True,type=Path)
    opts=a.parse_args()
    generate(opts.herd,opts.out)
