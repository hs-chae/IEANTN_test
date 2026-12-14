"""Change the lower bound of the source bit scan and check the failed theorem."""
import argparse
import os
from pathlib import Path
import subprocess

from fp_control_mutations import HERE, reject, replace_once


def check(xml, output):
    output.mkdir(parents=True)
    before = '["for", "i", "=", "0", "to", "N", "-", "1"]'
    after = '["for", "i", "=", "1", "to", "N", "-", "1"]'
    (output/'MoveXML.lean').write_text(replace_once(xml.read_text(),before,after))
    env = {**os.environ,'LEAN_PATH':str(output)+os.pathsep+os.environ['LEAN_PATH']}
    subprocess.run(['lean','-o','MoveXML.olean','MoveXML.lean'],cwd=output,env=env,check=True)
    file = output/'DupDecode.lean'
    file.write_bytes((HERE/'OriginalClosure/DupDecode.lean').read_bytes())
    reject(output,file,'parsed',env)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('xml',type=Path)
    parser.add_argument('output',type=Path)
    args = parser.parse_args()
    check(args.xml.resolve(),args.output.resolve())
