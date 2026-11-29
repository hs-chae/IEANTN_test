#!/usr/bin/env python3
"""Untrusted C candidate AST generator; Lean's independent grammar proves fidelity."""
import argparse,hashlib,importlib.util,json,re,sys
from pathlib import Path
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
HEADER='''/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
'''
def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--source',type=Path,required=True)
    ap.add_argument('--stem',required=True)
    ap.add_argument('--namespace',required=True)
    ap.add_argument('--out',type=Path,required=True)
    a=ap.parse_args()
    if a.out.exists():raise ValueError('Fresh generation output required')
    parser_path=ROOT/'Solutions/RH080Study.v1/pv/parse_source.py'
    spec=importlib.util.spec_from_file_location('existing_untrusted_scalar_parser',parser_path)
    parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
    raw=a.source.read_bytes();text=raw.decode('ascii');functions=parser.Parser(text).functions()
    a.out.mkdir(parents=True)
    prefix=HEADER+'''import GoldbachDirect.Correspondence.Specification
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace '''+a.namespace+'''\nopen GoldbachDirect
'''
    definitions='\n'.join('def '+name+'_ast : Function :=\n  '+term+'\n'for name,term in functions)
    items=['.include .stdint','.include .stdio']+['.function '+name+'_ast'for name,_ in functions]
    definitions+='\ndef program : Program := ['+', '.join(items)+']\nend '+a.namespace+'\n'
    (a.out/(a.stem+'AST.lean')).write_text(prefix+definitions)
    chars=', '.join('Char.ofNat '+str(x)for x in raw)
    tokens=re.findall(r'"(?:[^"\\]|\\.)*"|[A-Za-z0-9_]+|==|!=|<=|>=|&&|\|\||[^\s]',re.sub(r'/\*.*?\*/','',text,flags=re.S))
    body='\ndef sourceChars : List Char := ['+chars+']\ndef source : String := String.ofList sourceChars\n'
    body+='\ndef expectedTokens : List String := '+json.dumps(tokens)+'\n'
    body+='''
def checkedSyntax (s : String) (p : Program) : Bool :=
  checkedSource s p && Correspondence.supportedProgramSyntax p &&
    Correspondence.preprocessingAccepted s

theorem checkedSyntax_sound {s : String} {p : Program}
    (checked : checkedSyntax s p = true) : Correspondence.SourceSyntaxCorresponds s p := by
  simp only [checkedSyntax, Bool.and_eq_true] at checked
  exact .derived (checkedSource_lexes checked.1.1)
    (Correspondence.supportedProgramSyntax_sound checked.1.2)
    (Correspondence.preprocessingAccepted_sound checked.2)

theorem actual_lexed : tokenize source = some expectedTokens := by
  unfold tokenize
  simp only [source, String.toList_ofList, String.length_ofList]
  decide +kernel

theorem actual_ast_tokens : program.tokens = expectedTokens := by
  simp (config := { maxSteps := 10000000 }) only [program, Program.tokens, Top.tokens,
    Function.tokens, '''+', '.join(name+'_ast'for name,_ in functions)+''',
    Stmt.tokens, Expr.tokens, Literal.tokens, CType.tokens, Binary.token,
    comma, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.nil_append, List.append_nil]
  decide +kernel

theorem actual_ast_guard : Correspondence.supportedProgramSyntax program = true := by
  decide +kernel

theorem actual_preprocessing : Correspondence.preprocessingAccepted source = true := by
  unfold Correspondence.preprocessingAccepted
  simp only [source, String.toList_ofList]
  decide +kernel

theorem actual_source_checked : checkedSyntax source program = true := by
  simp [checkedSyntax, checkedSource, actual_lexed, actual_ast_tokens,
    actual_ast_guard, actual_preprocessing]

theorem actual_source_syntax : Correspondence.SourceSyntaxCorresponds source program :=
  checkedSyntax_sound actual_source_checked

#print axioms actual_source_syntax
end '''+a.namespace+'\n'
    (a.out/(a.stem+'Source.lean')).write_text(prefix.replace('import GoldbachDirect.Correspondence.Specification','import '+a.stem+'AST')+body)
    execution=(ROOT/'Solutions/RH080Next.v1/pv/lean/WindowExecution.lean').read_text()
    execution=execution.replace('import WindowAST','import '+a.stem+'AST').replace('RH080Next.WindowPV',a.namespace)
    (a.out/(a.stem+'Execution.lean')).write_text(execution)
    receipt={'status':'GENERATED_UNTRUSTED_CANDIDATES_NOT_VERIFICATION','source':str(a.source),'source_sha256':hashlib.sha256(raw).hexdigest(),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'parser_sha256':hashlib.sha256(parser_path.read_bytes()).hexdigest(),'functions':[n for n,_ in functions],'files':[{'file':p.name,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}for p in sorted(a.out.glob('*.lean'))]}
    (a.out/'GENERATION.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))
if __name__=='__main__':main()
