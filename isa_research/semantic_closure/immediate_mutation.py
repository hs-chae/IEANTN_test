"""Detect a reversed replicated exponent bit against the independent FP literals."""
import argparse
import os
from pathlib import Path

from fp_control_mutations import HERE, reject, replace_once


def check(out):
    out.mkdir(parents=True)
    file = out/'ImmediateFloat.lean'
    file.write_text(replace_once((HERE/'OriginalClosure/ImmediateFloat.lean').read_text(),
        'if w.getLsbD r.repIndex then 2^repeatWidth-1 else 0',
        'if w.getLsbD r.repIndex then 0 else 2^repeatWidth-1'))
    reject(out,file,'originals',os.environ)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    check(parser.parse_args().output.resolve())
