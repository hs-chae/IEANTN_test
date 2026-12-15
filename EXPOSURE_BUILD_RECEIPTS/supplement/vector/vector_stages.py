# Copyright (c) 2026 IEANTN contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: OpenAI (Codex)
"""Reproducible split build of the inherited SourceVectorPNT solution. Ubuntu 22.04 amd64."""
import argparse, hashlib, json, os, shutil, subprocess as sp, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SNAPSHOT = 'https://snapshot.ubuntu.com/ubuntu/20261115T000000Z/pool/main/b/binutils/'
PINS = {
    'binutils-x86-64-linux-gnu': '6752566855c79448f8173e61eacde2ef582299480f1abcf4c2ba7ce84718ef32',
    'libbinutils': 'c5a7c354cf986126edc80ec615c0041c19e5b554433857cc66858803d4552296',
    'libctf0': 'fc893da8cdbbb5770eb382a0e63fde1e7aafdc948addefe80f285fb213307c5c',
}
LIBS = {
    'bin/x86_64-linux-gnu-ld.bfd': '58937fc20c21e147883b4fdaa0fc7438a8e8f2bb886cfcaa4896100ca91139e7',
    'lib/x86_64-linux-gnu/libbfd-2.38-system.so': 'f9ca64d035c483bbfac32ca550074c20398ae2f0bb84dd989059dadb9cea8a1e',
    'lib/x86_64-linux-gnu/libctf.so.0.0.0': 'a9100b1d6160d12b3467214831819f557f1e327e65cf55f249e88c2c5d110e06',
}

def run(*cmd, **kwargs):
    print('RUN', *cmd, flush=True)
    sp.run(list(map(str, cmd)), check=True, **kwargs)

def pin(path, expected):
    if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError('SHA-256 mismatch for ' + str(path))

def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('stage', choices=['prepare','base','append','probe'])
    ap.add_argument('repo', type=Path)
    ap.add_argument('scratch', type=Path)
    ap.add_argument('--packages', type=Path)
    ap.add_argument('--toolchain', type=Path)
    ap.add_argument('--debs', type=Path, help='Directory of previously downloaded pinned packages')
    ap.add_argument('--bwrap', default='bwrap')
    ap.add_argument('--resume', type=Path, nargs=3, metavar=('SOURCE','ENV','BASE'),
                    help='Append or probe using a previous materialization and checked base')
    ap.add_argument('--audit-built', type=Path, help='Probe only. Also rerun the two final independent Lean checks on a prior build')
    a = ap.parse_args()
    n,w = a.repo.resolve(),a.scratch.resolve()
    if w.is_relative_to(n) or n.is_relative_to(w):
        raise ValueError('Separate scratch and checkout required')
    p, env, packages, base, archive = w/'vector', w/'environment.json', (a.packages or n/'.lake/packages').resolve(), w/'fresh4057', w/'archive'
    if a.resume:
        need_resume = (a.stage in ('append','probe'))
        if not need_resume: raise ValueError('Use a completed base only with append or probe')
        p,env,base=(f.resolve()for f in a.resume)
    if a.stage=='prepare':
        w.mkdir(parents=True,exist_ok=False)
        archive.mkdir()
        tool = a.toolchain or Path(sp.check_output(['elan','which','lean'],cwd=n,text=True).strip()).parents[1]
        for key,digest in PINS.items():
            filename = key + '_2.38-4ubuntu2.12_amd64.deb'
            f = archive/filename
            if a.debs:
                shutil.copyfile(a.debs/filename,f)
            else:
                run('curl','-fsSL','--retry','2',SNAPSHOT+filename,'-o',f)
            pin(f,digest)
            run('dpkg-deb','--extract',f,archive)
        run(sys.executable,'-I','-B',n/'EXPOSURE_BUILD_RECEIPTS/materialize_vector.py',n,p)
        run(sys.executable,'-I','-B',p/'prepare_environment.py','--toolchain',tool,'--mathlib',packages/'mathlib','--packages',packages,'--out',env)
    record = json.loads(env.read_text())
    compiler = Path(record['compiler'])
    pin(compiler,'e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550')
    pin(p/'reproduce.py','f18ce5983d11b653ca64b85f040b2d616d6c15b5bfce406c8a6a991e03458dfd')
    for filename,digest in LIBS.items():
        pin(archive/'usr'/filename,digest)
    if a.stage=='base':
        # Run the exact stage used by the public full replay. Suppress Python caches.
        run(sys.executable,'-I','-B',p/'Dependencies/moment/base/base/reproduce.py',
            '--environment',env,'--out',base,'--jobs','8',
            *[part for key in ('point','frame','edge','cell','weight','slope') for part in ('--'+key+'-jobs','8')],
            env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1'))
        return
    # Prepare and probe run only the input preflight. Append checks the complete 4057
    # object bank and its source, numerical and execution receipts again before use.
    py = Path(sys.executable).resolve()
    options = ['unshare','--user','--map-root-user','--net','--',a.bwrap,
               '--die-with-parent','--new-session','--unshare-pid','--unshare-uts','--unshare-ipc',
               '--unshare-user','--disable-userns','--cap-drop','ALL','--clearenv',
               '--setenv','PATH','/usr/bin:/bin:'+str(compiler.parent),'--setenv','HOME','/tmp','--setenv','LANG','C.UTF-8']
    ro = [Path('/usr'),Path('/etc/ld.so.cache'),compiler.parents[1],p,env,HERE/'vector_resume.py']
    if not py.is_relative_to('/usr'):
        ro.append(py.parents[1])
    if Path(sys.executable)!=py and not Path(sys.executable).is_relative_to('/usr'):
        options += ['--symlink',py,sys.executable]
    deps = [Path(dep['source']).resolve() for dep in record['generic_dependencies']]
    ro.extend(deps)
    options += ['--setenv','GIT_CONFIG_COUNT',str(len(deps))]
    for i,dep in enumerate(deps):
        options += ['--setenv','GIT_CONFIG_KEY_'+str(i),'safe.directory','--setenv','GIT_CONFIG_VALUE_'+str(i),dep]
    if a.stage=='append':
        ro.append(base)
    if a.audit_built:
        if a.stage!='probe':raise ValueError('For existing builds use probe')
        audited=a.audit_built.resolve()
        ro.extend((audited,base))
    for f in ro:
        options += ['--ro-bind',f,f]
    for f in LIBS:
        options += ['--ro-bind',archive/'usr'/f,Path('/usr')/f]
    options += ['--symlink','usr/bin','/bin','--symlink','usr/lib','/lib','--symlink','usr/lib64','/lib64',
                '--tmpfs','/tmp','--proc','/proc','--dev','/dev']
    if a.stage=='append':
        out=w/'append'
        out.mkdir()
        run(*options,'--bind',out,out,'--chdir',out,py,'-I','-B',HERE/'vector_resume.py',p,base,env,out)
    else:
        run(*options,'--chdir','/tmp','bash','-eu','-c',
            'echo "$1  /usr/bin/ld" | sha256sum -c -; /usr/bin/ld --version; "$2" --version; "$3" -I -B "$4" --check-inputs-only --out /tmp/inputs; cat /tmp/inputs/RECEIPT.json',
            'probe',LIBS['bin/x86_64-linux-gnu-ld.bfd'],compiler,py,p/'reproduce.py')

        if a.audit_built:
            leanpath=':'.join(map(str,[audited/'objects',audited/'fresh4486/objects']+[k['objects'] for k in record['generic_dependencies']]))
            args=[*options,'--chdir',p,'--setenv','LEAN_NUM_THREADS','1','--setenv','LEAN_PATH']
            run(*args,leanpath,compiler,'-j1','-R',audited,audited/'AuditStd3.lean')
            run(*args,str(audited/'expected-objects')+':'+leanpath,compiler,'--run',p/'AuditExact.lean')
            pilot=p/'Application/lean/SynergyVectorC300/Pilot.lean'
            cmd=[*args,leanpath,compiler,'-j1','-R',p/'Application/lean',pilot]
            f=w/'pilot.stdout'
            data=sp.check_output(list(map(str,cmd)),stderr=sp.STDOUT)
            print(data.decode('utf-8'),flush=True)
            with f.open('xb') as output: output.write(data)

if __name__=='__main__':
    main()
