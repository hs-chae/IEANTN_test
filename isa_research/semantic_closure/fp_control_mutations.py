"""Challenge operand selection and exception order in elaborated source semantics."""
import argparse
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError('mutation does not identify one semantic choice')
    return text.replace(old, new)


def reject(directory, file, theorem, env):
    text = file.read_text()
    first = text[:text.index('theorem ' + theorem + ' ')].count('\n') + 1
    following = re.search(r'^((private )?(def|theorem)|end) ', '\n'.join(text.splitlines()[first:]), re.M)
    end = first + (following.string[:following.start()].count('\n') if following else len(text.splitlines()))
    result = subprocess.run(['lean', '-s', '65536', str(file)], cwd=directory,
                            env=env, capture_output=True, text=True)
    log = result.stdout + result.stderr
    (directory / 'rejection.log').write_text(log)
    errors = [int(n) for n in re.findall(r'\.lean:(\d+):\d+: error:', log)]
    if not result.returncode or not any(first <= n <= end for n in errors):
        raise ValueError('missing kernel rejection in ' + theorem + '\n' + log[-1200:])
    print('SEMANTIC REJECTION', theorem, flush=True)


def check(xml, out):
    select = out / 'reversed-select'
    select.mkdir(parents=True)
    old = '"then", "V", "[", "n", "]", "else", "V", "[", "m", "]"'
    new = '"then", "V", "[", "m", "]", "else", "V", "[", "n", "]"'
    (select / 'ControlXML.lean').write_text(replace_once(xml.read_text(), old, new))
    env = {**os.environ, 'LEAN_PATH': str(select) + os.pathsep + os.environ['LEAN_PATH']}
    subprocess.run(['lean', '-o', 'ControlXML.olean', 'ControlXML.lean'], cwd=select, env=env, check=True)
    decode_file = select / 'FPControlDecode.lean'
    decode_file.write_bytes((HERE / 'OriginalClosure/FPControlDecode.lean').read_bytes())
    reject(select, decode_file, 'operation_checked', env)

    status = out / 'invalid-before-denorm'
    status.mkdir()
    effect = status / 'FPCompareEffect.lean'
    old = '''applyEvent a.inputDenorm .denorm fpcr fpsr fun first =>
    applyEvent b.inputDenorm .denorm fpcr first fun second =>
      applyEvent pair.2 .invalid fpcr second (.done pair.1)'''
    new = '''applyEvent pair.2 .invalid fpcr fpsr fun first =>
    applyEvent a.inputDenorm .denorm fpcr first fun second =>
      applyEvent b.inputDenorm .denorm fpcr second (.done pair.1)'''
    effect.write_text(replace_once((HERE / 'OriginalClosure/FPCompareEffect.lean').read_text(), old, new))
    reject(status, effect, 'signaling', os.environ)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('xml', type=Path)
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    check(args.xml.resolve(), args.out.resolve())
