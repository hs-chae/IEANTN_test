"""Search the graph's declared dependencies and local proof files. Use --help for options."""
from pathlib import Path
import argparse,json
def main():
 a=argparse.ArgumentParser(description=__doc__)
 a.add_argument('query')
 a.add_argument('--uses',action='store_true',help='list conclusions that require the matching declaration')
 a.add_argument('--details',action='store_true',help='show complete records')
 a.add_argument('--files',action='store_true',help='also find matching source filenames')
 args=a.parse_args();n=Path(__file__).resolve().parents[1];r=json.loads((n/'conclusions.json').read_text())
 q=args.query.casefold()
 for k,v in sorted(r.items()):
  match=any(q in z.casefold()for z in v['closure'])if args.uses else q in k.casefold() or q in str(v['statement']).casefold()
  if match:
   print(k, json.dumps(v,ensure_ascii=False)if args.details else '<- '+' '.join(v['direct']))
 if args.files:
  for p in sorted(n.rglob('*')):
   if p.is_file() and q in p.name.casefold():print(p.relative_to(n))
if __name__=='__main__':main()
