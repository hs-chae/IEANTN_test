from match import *
defs={
'nu':'''p=/network/Solutions/FKS2Numerics.v2/applications/fks2_scalar_fp
gcc -O2 -std=c11 -fno-fast-math -ffp-contract=off -frounding-math "$p"/{fks2,harness}.c -lm -o eval; ./eval''',
'transport':'''p=/network/Solutions/FKS2Numerics.v5/c
gcc -O2 -std=c11 -fno-fast-math -ffp-contract=off -frounding-math "$p"/*.c -lm -o eval; ./eval''',
'cover':'''gcc -std=c11 -O2 /network/Additional/Cover/c/drivers-ast/cover_3273_d125.c -o eval; ./eval >words.bin
python3 -I - <<'END'
from struct import iter_unpack
import math
count,*a=[x[0]for x in iter_unpack('<Q',open('words.bin','rb').read())]
if len(a)!=count or count!=454:raise ValueError(count)
for i,j in zip([3273]+a,a):
 if not (i<j and 125*j<=126*i and all(j%d for d in range(2,math.isqrt(j)+1))):raise ValueError((i,j))
print(count,a[0],a[-1])
END''',
'witness':'''gcc -std=c11 -O2 /network/Additional/Witness/witness/source/witness_verified_unit.c -o eval; ./eval >blocks.csv; wc -l blocks.csv; head -1 blocks.csv; tail -1 blocks.csv''',
'cuda':'''nvcc -std=c++20 -O2 -lineinfo -arch=sm_90 -Xcompiler=-Wall,-Wextra /network/Additional/Goldbach/applications/direct_cpp_cuda/direct_cpp_cuda/main.cu -o eval
./eval 4 1000000 10001 7 255 pairs.bin
python3 -I - <<'END'
from struct import iter_unpack
b=bytearray([1])*1000001;b[0:2]=b'00'
for i in range(2,1001):
 if b[i]==1:b[i*i::i]=bytes(len(b[i*i::i]))
a=list(iter_unpack('<I',open('pairs.bin','rb').read()))
if len(a)!=499999 or any(not (2<=p<=999998-2*j and b[p]==b[1000000-2*j-p]==1) for j,(p,) in enumerate(a)):raise ValueError('witnesses')
print('all pairs checked')
END''',
'fft':'''gcc -std=c11 -O2 /network/Solutions/RH080Next.v1/pv/fft/w4_fft.c -o eval; ./eval''',
'fftLib':'''ls /usr/include/fftw3.h; ls /usr/lib/x86_64-linux-gnu/libfftw3.so*''',
'core':'''python3 -B core.py >built.jsonl; wc -l built.jsonl''',
'leanCover':'''python3 /network/tools/prove.py --root /network/Additional/Cover/lean --out /work/out LCMSourcePV.PrimeCover.DriverVerified; tail -12 out/*DriverVerified.txt''' }
common='''p=/network/Solutions
roots=()
for a in $p/FKS2Numerics.v2/applications/*/lean $p/CH2.v{1,7} $p/QRHCH2.v5 $p/QRHPropagation.v1 $p/DudekPlattNumerics.v4 $p/FKS2.v2; do roots+=(--root "$a"); done
'''
defs['leanNu']=common+'''python3 /network/tools/prove.py --root /network --root "$p/FKS2Numerics.v2" "${roots[@]}" --out /work/out CalibrationSolution
echo -e "import CalibrationSolution\\n#print axioms FKS2Numerics.v2.challenge_nu_asymp_e30_le" >A.lean; LEAN_PATH=/work/out:$LEAN_PATH lean -j2 A.lean'''
defs['leanT']=common+'''python3 /network/tools/prove.py --root /network --root "$p/FKS2Numerics.v5" "${roots[@]}" --out /work/out FKS2Table4.Replay; tail -30 out/FKS2Table4.Replay.txt'''
def go(k):
 w=ROOT/'compute/work'/('smoke'+k)
 w.mkdir(exist_ok=False)
 if k=='core':shutil.copy2(ROOT/'tools/core.py',w)
 code=('#gpu\n'if k=='cuda'else '')+'set -eu\n'+defs[k]
 c=['/usr/bin/python3','-I',ROOT/'tools/isolated_compute.py','--work',w,'--network-input',ROOT/'compute/network/full','--timeout','2400','--','/bin/bash','--noprofile','--norc','-c',code]
 t=time.time()
 r=sp.run(c,capture_output=True)
 res=dict(script=code,exit=r.returncode,at=utc(),seconds=time.time()-t,stdout=sha(r.stdout),stderr=sha(r.stderr),text=r.stdout.decode(errors='replace')[-2600:],err=r.stderr.decode(errors='replace')[-800:],outputs={p.name:hashfile(p) for p in w.iterdir() if p.is_file()})
 save(ROOT/'receipts'/('smoke-'+k+'.json'),res);print(k,r.returncode,res['text'][-200:],res['err'][-300:],flush=True)
defs["witness23"]=defs["witness"].replace("gcc -std=c11","/generic/lean/bin/clang -std=c2x -isystem /usr/lib/gcc/x86_64-linux-gnu/11/include")
defs["scoped"]="g++ -std=c++17 -O2 -I/generic/lean/include /network/Solutions/ScopedWinnerSourcePV.v1/c/scoped_all.cpp -L/generic/lean/lib/lean -Wl,-rpath,/generic/lean/lib/lean -lleanshared -o eval; ./eval >words.txt; wc -l words.txt; head -3 words.txt"
with concurrent.futures.ThreadPoolExecutor(7) as pool:list(pool.map(go,sys.argv[1:]or defs))
