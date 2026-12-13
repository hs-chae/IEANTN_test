"""Compute the transitive closure of published XML links, including unresolved leaves.

The closure conservatively follows every source branch in each selected section. It
is a syntactic source inventory. A proof of dynamic helper resolution or
unreachability of a branch is a separate obligation.
"""
from collections import defaultdict
from pathlib import Path, PurePosixPath
import argparse
import csv
import hashlib
import io
import json
import tarfile
import xml.etree.ElementTree as ET

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ARCHIVE = '723947251538992fcdfc6ca64223f2b410808df25461b012b42997db45edaa65'
RELEASE = 'ISA_A64_xml_v86A-2019-12'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def build(path):
    with path.open('rb') as file:
        if hashlib.file_digest(file, 'sha256').hexdigest() != ARCHIVE:
            raise ValueError('wrong official release')
    with (ROOT/'binary_lcm/asl/coverage.csv').open() as fd:
        pages = {row['xml_page'] for row in csv.DictReader(fd)}
    with (ROOT/'isa_research/fp/audit/arm-forms.tsv').open() as fd:
        pins = {r['form']+'.xml': r['sha256'] for r in csv.DictReader(fd,delimiter='\t')}
    pages.update(pins)
    lib = 'shared_pseudocode.xml'
    sections, anchors, roots, files = {}, defaultdict(set), set(), {}
    with tarfile.open(path,'r:gz') as archive:
        for member in archive:
            file = PurePosixPath(member.name)
            if file.parent != PurePosixPath(RELEASE) or file.name not in pages | {lib}:
                continue
            raw = archive.extractfile(member).read()
            name = file.name
            files[name] = digest(raw)
            if name in pins and pins[name] != files[name]:
                raise ValueError(f'form identity mismatch for {name}')
            for i, section in enumerate(ET.fromstring(raw).iter('ps')):
                for j, body in enumerate(section.findall('pstext')):
                    key = f'{name}#{i}.{j}'
                    links = {(a.get('file',name),a.attrib['link']) for a in body.iter('a') if 'link' in a.attrib}
                    for anchor in body.iter('anchor'):
                        if 'link' in anchor.attrib:
                            anchors[name,anchor.attrib['link']].add(key)
                    sections[key] = (section.get('name'),body.get('section'),
                                     digest(''.join(body.itertext()).encode()),links)
                    if name != lib:
                        roots.add(key)
    if set(files) != pages | {lib} or not roots:
        raise ValueError('missing workload source')
    seen, leaves, todo, result = set(), set(), list(sorted(roots)), {}
    while todo:
        key = todo.pop()
        if key in seen:
            continue
        seen.add(key)
        name, phase, sha, links = sections[key]
        edges = {}
        for file,anchor in sorted(links):
            matches = sorted(anchors.get((file,anchor),set()))
            edges[f'{file}#{anchor}'] = matches
            if not matches:
                leaves.add(f'{file}#{anchor}')
            todo.extend(matches)
        result[key] = {'name':name,'section':phase,'text_sha256':sha,'edges':edges}
    return {'release':RELEASE,'archive_sha256':ARCHIVE,'files':files,'roots':sorted(roots),
            'reached':result,'unresolved_links':sorted(leaves)}


if __name__ == '__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('archive',type=Path)
    cli.add_argument('--write',action='store_true')
    args=cli.parse_args()
    graph=build(args.archive)
    target=HERE/'source-dependencies.json'
    if args.write:
        target.write_text(json.dumps(graph,ensure_ascii=False,sort_keys=True,separators=(',',':'))+'\n')
    elif graph!=json.loads(target.read_text()):
        raise SystemExit('published-link closure mismatch')
    print(f"{len(graph['files'])} files, {len(graph['roots'])} source sections, "
          f"{len(graph['reached'])} reachable sections, {len(graph['unresolved_links'])} unresolved links")
