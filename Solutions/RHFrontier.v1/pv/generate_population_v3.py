#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors. Apache-2.0; see LICENSE.
"""Deterministically instantiate original recursive FFT with the new exact input.
This generator and its outputs are untrusted until the corresponding Lean proofs pass.
"""
import argparse, hashlib, json, re
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
CONVERTER='uint64_t convert_bound(uint64_t *a,uint64_t n) {\n  if (n < 3ULL) { return 18446744073709551615ULL; }\n  uint64_t i=3ULL;\n  while (i<n) { if (a[i]!=0ULL) { return 18446744073709551615ULL; } i=(i+1ULL); }\n  if (a[0ULL]>=1000000000ULL) { return 18446744073709551615ULL; }\n  if (a[1ULL]>=1000000000ULL) { return 18446744073709551615ULL; }\n  if (a[2ULL]>18ULL) { return 18446744073709551615ULL; }\n  uint64_t high=(1000000000000000000ULL*a[2ULL]);\n  uint64_t low=(a[0ULL]+(1000000000ULL*a[1ULL]));\n  if (low>(18446744073709551615ULL-high)) { return 18446744073709551615ULL; }\n  return (high+low);\n}\n'

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def need(ok,message):
    if not ok:raise ValueError(message)
def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--out',type=Path,required=True)
    args=ap.parse_args()
    need(not args.out.exists(),'fresh output directory required')
    data=ROOT/'Solutions/RHFrontier.v1/gaps/PopulationAffineData.lean'
    original=ROOT/'Solutions/RH080Next.v1/pv/fft/fap_fft_recursive.c'
    need(sha(data)=='9d04a9db47da66ce2c66197fb32fa9574516f3c6ab3db2b8276aab35130e8e91','frozen data differs')
    need(sha(original)=='c1b958953998c2b655a40b3e25689a33c28d36ab2d145fdb22547a47ff5aa558','original source differs')
    match=re.search(r'def encoded : List Nat := \[(.*?)\]',data.read_text(),re.S)
    need(match is not None,'exact coefficient list absent')
    encoded=[int(x.strip())for x in match.group(1).split(',')]
    need(len(encoded)==400 and all(0<=x<2*10**16 for x in encoded),'input bounds')
    def tree(a,b):
        if b==a+1:return 'return '+str(encoded[a])+'ULL;'
        m=(a+b)//2
        return 'if (j < '+str(m)+'ULL) { '+tree(a,m)+' } else { '+tree(m,b)+' }'
    selector='uint64_t encoded_node(uint64_t j) {\n  if (j >= 400ULL) { return 10000000000000000ULL; }\n  '+tree(0,400)+'\n}\n'
    source=original.read_text();a=source.index('uint64_t encoded_node');b=source.index('uint64_t zero_words',a)
    source=source[:a]+selector+'\n'+source[b:]
    source=source.replace('/* Separate recursive FFT source port; verification incomplete. */','/* Copyright (c) 2026 IEANTN contributors. Apache-2.0.\n   New population input; source execution/ANT completion recorded separately. */')
    source=source.replace('fap_recursive_norm_upper','population_recursive_norm_upper')
    a=source.index('uint64_t convert_bound(');b=source.index('uint64_t fft_recursive(',a)
    source=source[:a]+CONVERTER+source[b:]
    args.out.mkdir(parents=True)
    source=source.replace('((first+second)+20ULL)','((first+second)+100ULL)')
    target=args.out/'population_fft_recursive_v3.c';target.write_text(source)
    coefficients=[(x-10**16)//10000 for x in encoded]
    need(all((x-10**16)%10000==0 for x in encoded),'1e12 coefficient scaling')
    witness=args.out/'witness.json';witness.write_text(json.dumps({'m':80,'scale':10**12,'coefficients':coefficients},separators=(',',':'))+'\n')
    receipt=dict(status='GENERATED_NOT_VERIFIED',data_sha256=sha(data),original_source_sha256=sha(original),source_sha256=sha(target),witness_sha256=sha(witness),generator_sha256=sha(Path(__file__)))
    (args.out/'RESULT.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))
if __name__=='__main__':main()
