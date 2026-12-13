"""Render the portable checkpoint from the same claim table read in Git."""
from collections import Counter
from pathlib import Path
import csv
import html
import re

HERE=Path(__file__).resolve().parent

def text(s):
    return re.sub(r'`([^`]+)`',r'<code>\1</code>',html.escape(s))

def render():
    lines=(HERE/'RESULT.md').read_text().splitlines()
    with (HERE/'obligations.csv').open() as f:
        rows=list(csv.DictReader(f))
    open_counts=Counter(r['id'].split('.')[0] for r in rows if r['status'] in {'OPEN','IN_PROGRESS','BLOCKED'})
    body=['<h1>Binary ISA semantic verification</h1><p class="status">Incomplete · 13 December 2026</p>']
    body.append('<p>'+', '.join(f'{g}: {open_counts[g]} open' for g in sorted(open_counts))+'.</p>')
    table=False
    for line in lines:
        if not line or line.startswith('# ') or line.startswith('|---'):
            continue
        if line.startswith('|'):
            cells=[text(x.strip()) for x in line.strip('|').split('|')]
            if not table:
                body.append('<table><thead><tr>'+''.join('<th>'+v+'</th>' for v in cells)+'</tr></thead><tbody>')
                table=True
            else:
                body.append('<tr>'+''.join('<td>'+v+'</td>' for v in cells)+'</tr>')
        else:
            if table:
                body.append('</tbody></table>');table=False
            if line.startswith('## '):
                body.append('<h2>'+text(line[3:])+'</h2>')
            else:
                body.append('<p>'+text(line)+'</p>')
    if table:
        body.append('</tbody></table>')
    return """<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Binary ISA semantic verification</title><style>
    :root{color-scheme:light dark}body{font:1rem/1.55 system-ui,sans-serif;max-width:64rem;margin:2rem auto;padding:0 1rem}h1{font-size:clamp(1.6rem,4vw,2.5rem);margin-bottom:0}.status{color:#977017;font-weight:650}table{width:100%;border-collapse:collapse}td,th{text-align:left;vertical-align:top;padding:.7rem;border-bottom:1px solid #8886}td:first-child{font-weight:650}code{overflow-wrap:anywhere}h2{font-size:1.28rem}@media(max-width:650px){table,tbody,tr,td{display:block}thead{display:none}tr{padding:.5rem 0;border-top:1px solid}td{padding:.3rem 0;border:none}td:last-child:before{content:"Open scope · ";font-weight:650}}
    </style></head><body><main>"""+'\n'.join(body)+'</main></body></html>\n'

if __name__=='__main__':
    (HERE/'REPORT.html').write_text(render())
