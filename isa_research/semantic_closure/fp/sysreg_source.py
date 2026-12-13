"""Pin and extract the contemporary AArch64 FPCR and FPSR register field XML."""
import hashlib
import json
from pathlib import Path
import shutil
import tarfile
import tempfile
import urllib.request
from xml.etree import ElementTree

DISTRIBUTION = 'SysReg_xml_v86A-2019-12'
SHA256 = '0af9c75ba38575142faef9f40a688d7ae18753138164940f8d9447d3df1d6f97'
URL = 'https://developer.arm.com/-/media/developer/products/architecture/armv8-a-architecture/2019-12/'+DISTRIBUTION+'.tar.gz'
HERE = Path(__file__).resolve().parent

def extract(archive):
    with archive.open('rb') as src:
        if hashlib.file_digest(src,'sha256').hexdigest()!=SHA256:
            raise ValueError('unexpected register archive digest')
    doc = dict(url=URL,archive_sha256=SHA256,registers={})
    with tarfile.open(archive,'r:gz') as src:
        for register in ['FPCR','FPSR']:
            name = f'{DISTRIBUTION}/AArch64-{register.lower()}.xml'
            data = src.extractfile(name).read()
            fields = []
            for elem in ElementTree.fromstring(data).iter('field'):
                key = elem.findtext('field_name')
                if key == '0':
                    continue
                fields.append([key,int(elem.findtext('field_msb')),int(elem.findtext('field_lsb'))])
            if len({f[0] for f in fields})!=len(fields):
                raise ValueError('ambiguous named register field')
            doc['registers'][register]=dict(file=name,sha256=hashlib.sha256(data).hexdigest(),fields=fields)
    return doc

def check(archive,target,write=False):
    if archive is None:
        with tempfile.TemporaryDirectory() as temp:
            local=Path(temp)/(DISTRIBUTION+'.tar.gz')
            with urllib.request.urlopen(URL,timeout=45) as source, local.open('wb') as out:
                shutil.copyfileobj(source,out)
            return check(local,target,write)
    doc=extract(archive)
    manifest=HERE/'arm-registers.json'
    if write:
        manifest.write_text(json.dumps(doc,indent=2,sort_keys=True)+'\n')
    elif json.loads(manifest.read_text())!=doc:
        raise ValueError('register field extraction mismatch')
    if target:
        code=['namespace SemanticFPInput']
        for reg,entry in doc['registers'].items():
            items=[f'({json.dumps(name)}, {hi}, {lo})' for name,hi,lo in entry['fields']]
            code.append(f'def fields{reg} : List (String × Nat × Nat) := ['+', '.join(items)+']')
        (target/'SemanticFPInput/Registers.lean').write_text('\n'.join([*code,'end SemanticFPInput','']))
