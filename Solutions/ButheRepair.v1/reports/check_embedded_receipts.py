#!/usr/bin/env python3
"""Check every exact gzip/JSON receipt embedded in the offline report."""
import argparse,base64,gzip,hashlib,json
from html.parser import HTMLParser
from pathlib import Path


def require(ok,message):
    if not ok:raise ValueError(message)


class Downloads(HTMLParser):
    def __init__(self):super().__init__();self.links={}
    def handle_starttag(self,tag,attrs):
        if tag!='a':return
        a=dict(attrs)
        if 'download'in a:self.links.setdefault(a['download'],[]).append(a.get('href',''))


def clean_structure(value,path=''):
    if isinstance(value,dict):
        for key,item in value.items():
            require(key.lower()not in {'headers','http_headers','response_headers','cookie','cookies','set-cookie','authorization'},
                    'Private HTTP response field in exported receipt: '+path+'/'+key)
            clean_structure(item,path+'/'+key)
    elif isinstance(value,list):
        for i,item in enumerate(value):clean_structure(item,path+'/'+str(i))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--report',type=Path,required=True)
    p.add_argument('--evidence-root',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args();require(not args.output.exists(),'Fresh output receipt required')
    data=args.report.read_bytes();meta=json.loads(args.report.with_suffix('.build.json').read_text())
    require(hashlib.sha256(data).hexdigest()==meta['html_sha256'],'Report/build identity differs')
    parser=Downloads();parser.feed(data.decode('utf-8'));rows=[]
    for r in meta['receipts']:
        links=parser.links.get(r['download_name'],[])
        require(len(links)==1,'Receipt download is absent or ambiguous: '+r['relative'])
        prefix='data:application/gzip;base64,'
        require(links[0].startswith(prefix),'Unexpected gzip data URL')
        packed=base64.b64decode(links[0][len(prefix):],validate=True);plain=gzip.decompress(packed)
        require(hashlib.sha256(packed).hexdigest()==r['compressed_sha256'],'Compressed hash differs')
        require(hashlib.sha256(plain).hexdigest()==r['sha256'],'Decompressed hash differs')
        require(plain==(args.evidence_root/r['relative']).read_bytes(),'Embedded receipt differs from actual evidence')
        clean_structure(json.loads(plain));rows.append({'relative':r['relative'],'sha256':r['sha256'],
            'compressed_sha256':r['compressed_sha256'],'bytes':len(plain),'compressed_bytes':len(packed)})
    require(rows,'No embedded receipts checked')
    receipt={'status':'PASS_ALL_EMBEDDED_GZIP_JSON_RECEIPTS_EXACT_AND_NO_PRIVATE_HTTP_FIELDS',
        'report_sha256':hashlib.sha256(data).hexdigest(),'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'receipt_count':len(rows),'rows':rows,'scope':'Checks exact bytes and absence of structured HTTP response headers/cookies; not a mathematical proof or original-source re-verification.'}
    args.output.write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps({'status':receipt['status'],'receipts':len(rows)}))


if __name__=='__main__':main()
