"""Reject a mutated ELF byte index and replacement of the actual signed branch code."""
from pathlib import Path
import subprocess
import sys


def check(out):
    root = Path(__file__).resolve().parent/'OriginalClosure'
    out.mkdir()
    tests = [('FFTNativeSuffix', 'def coeff', 'some (Perm.rw,())', 'some (Perm.ro,())'),
             ('FFTApplication', '/-- Only the native input', 'let c ← bytes[i+2]?', 'let c ← bytes[i+1]?'),
             ('FFTGuard', 'private def memoryOnly', 'cond 13', 'cond 8'),
             ('FFTFetched', 'def fetchedStep', 'some (Perm.rx,())', 'some (Perm.rw,())')]
    for module, stop, original, replacement in tests:
        src = (root/(module+'.lean')).read_text().split(stop)[0]
        if original not in src:
            raise ValueError(f'missing mutation anchor in {module}')
        namespace = 'FFTNativeSuffix' if module == 'FFTNativeSuffix' else 'FFTApplication'
        src = src.replace(original,replacement) + f'\nend OriginalClosure.{namespace}\n'
        target = out/(module+'.lean')
        target.write_text(src)
        run = subprocess.run(['lean','-s','65536',str(target)],cwd=out,text=True,capture_output=True)
        log = run.stdout + run.stderr
        (out/(module+'.log')).write_text(log)
        if not run.returncode or 'error:' not in log or 'unknown module' in log or 'unexpected token' in log:
            raise ValueError(f'{module} counterfactual did not fail during proof checking')
        print(f'REJECTED {module}: {original} changed to {replacement}')


if __name__ == '__main__':
    check(Path(sys.argv[1]).resolve())
