"""Lossless extraction of layout and non-comment tokens in the archived ASL."""
import json
import re

TOKEN = re.compile(r""""(?:[^"\\]|\\.)*"|'[01]+'|[A-Za-z_][A-Za-z_0-9]*|\d+\.\d+|\d+|==|!=|>=|<=|&&|\|\||[^\s]""")

def rows(body):
    result = []
    for source in body.splitlines():
        code = source.split('//',1)[0].rstrip()
        if not code:
            continue
        column = len(code) - len(code.lstrip(' '))
        assert '\t' not in code
        tokens = TOKEN.findall(code)
        assert ''.join(''.join(tokens).split()) == ''.join(code.split())
        result.append((column,tokens))
    return result

def emit_rows(xml, target):
    data = []
    for name in ['FPUnpack','FPUnpackBase','FPProcessException','FPRoundingMode','FPDecodeRounding','FPRound','FPZero','FPAdd','FPSub','FPMul','FPDiv','FPProcessNaNs','FPProcessNaN','FPDefaultNaN','FPInfinity','FPMaxNormal','FPCompare']:
        ps, = [p for p in xml.iter('ps') if p.get('name','').endswith('/'+name)]
        body = ''.join(ps.find('pstext').itertext())
        raw = rows(body)
        lines = [f'({indent}, ['+', '.join(map(json.dumps,tokens))+'])' for indent,tokens in raw]
        data.append(f'def rows{name} : List (Nat × List String) := [\n  '+',\n  '.join(lines)+']')
    target.write_text('namespace SemanticFPInput\n'+'\n'.join(data)+'\nend SemanticFPInput\n')
