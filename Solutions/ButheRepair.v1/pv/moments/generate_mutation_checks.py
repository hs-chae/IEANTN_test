#!/usr/bin/python3
"""Untrusted adversarial C fixtures and independent-kernel lexer checks.
Every fixture differs from the frozen source, and must be rejected for its AST.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

MUTATIONS=[
 ('weakGuard','while (p <= (n / p))','while (p < (n / p))'),
 ('skipDivisor','p = (p + 1ULL)','p = (p + 2ULL)'),
 ('selectComposite','buthe_is_prime(n) > 0ULL','buthe_is_prime(n) == 0ULL'),
 ('wrongMoment','total = (total + n)','total = (total + i)'),
 ('loseLastEndpoint','10000001ULL - lo','10000000ULL - lo'),
 ('wrongPacking','100000000000000ULL','100000000000001ULL'),
 ('macroOverride',None,'#define buthe_is_prime(n) 1\n')]

def main():
    parser=argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    if args.out.exists():
        raise ValueError('Fresh mutation fixture directory required')
    args.out.mkdir(parents=True)
    source=Path(__file__).resolve().parent/'prime_block_moment.c'
    text=source.read_text()
    header='/-\nCopyright (c) 2026 IEANTN contributors. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: OpenAI (Codex)\n-/\n'
    lean=header+'import ButheMomentSource\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nnamespace ButheRepair.MomentPV.MutationTests\nopen GoldbachDirect\n'
    rows=[]
    for name,old,new in MUTATIONS:
        if old is None:
            fixture=new+text
        else:
            if text.count(old)!=1:
                raise ValueError('Mutation must change exactly one frozen occurrence')
            fixture=text.replace(old,new,1)
        path=args.out/(name+'.c');path.write_text(fixture)
        tokens=re.findall(r'"(?:[^"\\]|\\.)*"|[A-Za-z0-9_]+|==|!=|<=|>=|&&|\|\||[^\s]',
          re.sub(r'/\*.*?\*/','',fixture,flags=re.S))
        chars=', '.join('Char.ofNat '+str(n) for n in fixture.encode('ascii'))
        lean+=f'\ndef {name}Chars : List Char := [{chars}]\ndef {name} : String := String.ofList {name}Chars\ndef {name}Tokens : List String := '+json.dumps(tokens)+'\n'
        lean+=f'''theorem lexed_{name} : tokenize {name} = some {name}Tokens := by
  unfold tokenize
  simp only [{name},String.toList_ofList,String.length_ofList]
  decide +kernel

theorem mismatch_{name} : {name}Tokens ≠ expectedTokens := by
  decide +kernel

theorem rejects_{name} : {name}≠source ∧ checkedSyntax {name} program=false := by
  constructor
  · intro equality
    have tokens := congrArg tokenize equality
    rw [lexed_{name},actual_lexed] at tokens
    exact mismatch_{name} (Option.some.inj tokens)
  · simp [checkedSyntax,checkedSource,lexed_{name},actual_ast_tokens,mismatch_{name}]
#print axioms rejects_{name}
'''
        rows.append({'name':name,'fixture':str(path),'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
          'old':old,'new':new})
    lean+='end ButheRepair.MomentPV.MutationTests\n'
    lp=args.out/'ButheMomentMutationTests.lean';lp.write_text(lean)
    (args.out/'GENERATION.json').write_text(json.dumps({'status':'UNTRUSTED_MUTATION_PROPOSALS_REQUIRE_LEAN_BUILD',
      'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'rows':rows,
      'Lean_sha256':hashlib.sha256(lp.read_bytes()).hexdigest()},indent=2)+'\n')

if __name__=='__main__':
    main()
