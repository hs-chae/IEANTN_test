"""Reject a changed Arm Elem slice and loss of the first lane's sticky exception."""
import argparse
import os
from pathlib import Path
import subprocess

from fp_control_mutations import HERE, reject, replace_once


def check(xml, out):
    lanes = out / 'changed-lane-end'
    lanes.mkdir(parents=True)
    before = '["vector", "<", "(", "e", "+", "1", ")", "*", "size", "-", "1"'
    after = '["vector", "<", "(", "e", "+", "1", ")", "*", "size", "-", "2"'
    (lanes/'VectorXML.lean').write_text(replace_once(xml.read_text(), before, after))
    env = {**os.environ, 'LEAN_PATH': str(lanes)+os.pathsep+os.environ['LEAN_PATH']}
    subprocess.run(['lean', '-o', 'VectorXML.olean', 'VectorXML.lean'], cwd=lanes, env=env, check=True)
    elem = lanes/'VectorElem.lean'
    elem.write_bytes((HERE/'OriginalClosure/VectorElem.lean').read_bytes())
    reject(lanes, elem, 'slices_parsed', env)

    status = out/'lost-lower-status'
    status.mkdir()
    file = status/'VectorExecute.lean'
    file.write_text(replace_once((HERE/'OriginalClosure/VectorExecute.lean').read_text(),
        'RegisterSource.inexactFPSR acc.2 inexact','RegisterSource.inexactFPSR 0 inexact'))
    reject(status, file, 'loop_two', os.environ)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('xml', type=Path)
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    check(args.xml.resolve(), args.out.resolve())
