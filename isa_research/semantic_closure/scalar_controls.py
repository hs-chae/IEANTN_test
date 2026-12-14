"""Check that the Lean statements reject source mutations in the scalar FP path."""
import argparse
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
CASES = [
    ('add-uses-subtract', 'executeAdd', '"FPAdd"', '"FPSub"', 'ScalarDecode', 'source_parse'),
    ('reverse-upper-choice', 'rowsV', None, None, 'ScalarPorts', 'vector_source'),
    ('wrong-el2-target', 'rowsTrap', '"AdvSIMDFPAccessTrap", "(", "EL2", ")", ";"',
     '"AdvSIMDFPAccessTrap", "(", "EL1", ")", ";"', 'ScalarPorts', 'trap_classification'),
]


def mutated(text, block, before, after, name):
    i = text.index('def ' + block + ' :')
    j = text.find('\ndef ', i+1)
    if j < 0:
        j = text.index('\nend ScalarXML', i)
    body = text[i:j]
    if name == 'reverse-upper-choice':
        whole = '(8, ["_Z", "[", "n", "]", "=", "ZeroExtend", "(", "value", ")", ";"])'
        active = '(8, ["_Z", "[", "n", "]", "<", "vlen", "-", "1", ":", "0", ">", "=", "ZeroExtend", "(", "value", ")", ";"])'
        if body.count(whole) != 1 or body.count(active) != 1:
            raise ValueError('unrecognized source vector-write branches')
        body = body.replace(whole,'__WHOLE__').replace(active,whole).replace('__WHOLE__',active)
    else:
        expected = 2 if name == 'wrong-el2-target' else 1
        if body.count(before) != expected:
            raise ValueError('unexpected mutation site count for ' + name)
        body = body.replace(before,after)
    return text[:i] + body + text[j:]


def run(source, out):
    for name, block, before, after, module, theorem in CASES:
        dest = out/name
        dest.mkdir(parents=True,exist_ok=False)
        (dest/'ScalarXML.lean').write_text(mutated(source.read_text(),block,before,after,name))
        env = {**os.environ, 'LEAN_PATH':str(dest)+os.pathsep+os.environ['LEAN_PATH']}
        subprocess.run(['lean','-o','ScalarXML.olean','ScalarXML.lean'],cwd=dest,env=env,check=True)
        src = HERE/'OriginalClosure'/(module+'.lean')
        prefix = 'theorem '+theorem
        lines = src.read_text().splitlines()
        start, = [i+1 for i,s in enumerate(lines) if s.startswith(prefix+' ') or s.startswith(prefix+' (')]
        end = next((i for i,s in enumerate(lines[start:],start+1) if s.startswith(('theorem ','def ','end '))),len(lines)+1)
        check = subprocess.run(['lean','-s','65536',str(src)],cwd=HERE,env=env,stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT,text=True)
        (dest/'proof.log').write_text(check.stdout)
        if check.returncode == 0 or not any(f'{module}.lean:{i}:' in line and 'error:' in line
                for line in check.stdout.splitlines() for i in range(start,end)):
            raise ValueError(name+' did not fail at '+theorem)
        print(name+' rejected at '+theorem,flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('out',type=Path)
    args=parser.parse_args()
    run(args.source,args.out)
