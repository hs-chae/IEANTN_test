"""Rebuild the two ASLi prelude/OCaml slices from the original revision."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

from asl.prepare import FILES, REV

OUTPUT = Path(__file__).resolve().parent / 'LCMClosure/RoundingInput.lean'


def extract(repo):
    def source(name):
        data = subprocess.check_output(['git', '-C', repo, 'show', f'{REV}:{name}'])
        if hashlib.sha256(data).hexdigest() != FILES[name]:
            raise ValueError('unexpected original source ' + name)
        return data.decode().splitlines()

    primops = source('primops.ml')
    prelude = source('prelude.asl')
    sections = {'down': primops[88:96], 'up': primops[97:105],
                'downBuiltin': [prelude[62], *prelude[320:322]],
                'upBuiltin': [prelude[63], *prelude[323:325]]}
    lines = ['-- Generated from pinned ASLi source by legacy_round_source.py.',
             'namespace LCMClosure.RoundingInput']
    for key, body in sections.items():
        lines.append('def '+key+' : List String := [\n  '+',\n  '.join(map(json.dumps,body))+']')
    return '\n'.join(lines+['end LCMClosure.RoundingInput',''])


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('asli', type=Path)
    cli.add_argument('--emit', action='store_true')
    args = cli.parse_args()
    expected = extract(args.asli)
    if args.emit:
        OUTPUT.write_text(expected)
    elif expected != OUTPUT.read_text():
        raise ValueError('ASLi primitive inputs differ from original source')
