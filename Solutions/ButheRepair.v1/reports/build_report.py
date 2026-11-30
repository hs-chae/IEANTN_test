#!/usr/bin/env python3
"""Build the single offline Büthe repair report from actual source and evidence bytes."""
import argparse
import base64
import gzip
from datetime import datetime, timezone
import hashlib
from html import escape as esc
import json
from pathlib import Path
import re
import subprocess


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load(path):
    def unique(rows):
        result={}
        for key,value in rows:
            require(key not in result,'Duplicate JSON key: '+key)
            result[key]=value
        return result
    return json.loads(path.read_text(),object_pairs_hook=unique,
                      parse_constant=lambda value:(_ for _ in ()).throw(ValueError('Nonfinite JSON: '+value)))


def mi(text): return '<mi>' + esc(text) + '</mi>'
def mn(text): return '<mn>' + esc(str(text)) + '</mn>'
def mo(text): return '<mo>' + esc(text) + '</mo>'
def mt(text): return '<mtext>' + esc(text) + '</mtext>'
def row(*parts): return '<mrow>' + ''.join(parts) + '</mrow>'
def par(part): return row(mo('('), part, mo(')'))
def sub(a, b): return '<msub>' + a + b + '</msub>'
def sup(a, b): return '<msup>' + a + b + '</msup>'
def frac(a, b): return '<mfrac>' + a + b + '</mfrac>'
def root(a): return '<msqrt>' + a + '</msqrt>'
def log(a): return row(mi('log'), par(a))
def fun(name, a): return row(mi(name), par(a))
def integral(a, b, body): return row('<msubsup>' + mo('∫') + a + b + '</msubsup>', body, mo('d'), mi('t'))
def summation(condition, body): return row('<munder>' + mo('∑') + condition + '</munder>', body)
def math(body, inline=False):
    return ('<math xmlns="http://www.w3.org/1998/Math/MathML" display="' +
            ('inline' if inline else 'block') + '">' + body + '</math>')
def formula(body): return '<div class="formula">' + math(body) + '</div>'
def multiline(*bodies):
    return '<mtable columnalign="left" rowspacing=".35em">'+''.join('<mtr><mtd>'+b+'</mtd></mtr>' for b in bodies)+'</mtable>'


X, Y, T, P, Q, RR = map(mi, ['x', 'y', 't', 'p', 'q', 'r'])
TH = fun('θ', X)
PS = fun('ψ', X)
LX = log(X)
LY = log(Y)
DX = row(X, mo('−'), TH)
SQ = root(X)
RP = frac(row(mn(1427), mo('−'), fun('θ', mn(1426))), root(mn(1427)))
PHI = row(mi('Φ'), par(row(X, mo(','), Y)))


STYLE = r"""
:root{--ink:#172337;--muted:#506175;--line:#dce3e9;--blue:#154b88;--good:#12653e;--warn:#8d5700;--bad:#9b2737;--bg:#f3f6f8}
*{box-sizing:border-box}html{scroll-behavior:smooth}body{margin:0;background:var(--bg);color:var(--ink);font:16px/1.6 system-ui,-apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif}main{max-width:1060px;margin:0 auto;padding:28px 22px 64px}h1{font-size:clamp(28px,4vw,43px);line-height:1.14;letter-spacing:-.03em;margin:8px 0 16px}h2{font-size:25px;line-height:1.25;letter-spacing:-.02em;margin:46px 0 17px;border-bottom:2px solid #173c5c;padding-bottom:10px}h3{font-size:19px;line-height:1.3;margin:8px 0 13px}h4{font-size:16px;margin:20px 0 7px}p{margin:10px 0 15px}a{color:var(--blue);text-decoration-thickness:1px;text-underline-offset:3px;overflow-wrap:anywhere}a:hover{color:#081f43}a:focus-visible,summary:focus-visible{outline:3px solid #d18900;outline-offset:4px}code{font:13px/1.6 ui-monospace,SFMono-Regular,Consolas,monospace;overflow-wrap:anywhere}code.name{font-size:12px}.lead{font-size:19px;max-width:850px}.eyebrow{text-transform:uppercase;letter-spacing:.12em;font-size:12px;font-weight:800;color:var(--blue)}.meta,.small{font-size:13px;color:var(--muted)}.badge{display:inline-block;font-size:12px;font-weight:750;padding:3px 9px;border-radius:20px;background:#e9eef4;color:#354b64}.badge.good{background:#e1f1e9;color:var(--good)}.badge.warn{background:#fff0d4;color:var(--warn)}.badge.bad{background:#fbe6e9;color:var(--bad)}.cards{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:14px;margin:24px 0}.card,.finding,.panel{background:#fff;border:1px solid var(--line);border-radius:12px;padding:21px;min-width:0}.card strong{font-size:22px;display:block;line-height:1.2;margin:11px 0}.finding{margin:18px 0;border-left:5px solid var(--blue)}.finding.bad{border-left-color:var(--bad)}.finding.good{border-left-color:var(--good)}.finding.warn{border-left-color:#bd8a25}.finding .label{font-size:12px;text-transform:uppercase;font-weight:800;letter-spacing:.06em;color:var(--muted);margin:14px 0 4px}.note{border-left:3px solid #9badbd;padding:2px 0 2px 16px;color:var(--muted);font-size:14px}.toc{display:flex;flex-wrap:wrap;gap:8px 18px;background:white;padding:15px 18px;border-radius:10px;border:1px solid var(--line)}.toc a{font-size:14px}.formula{max-width:100%;overflow-x:auto;padding:8px 2px;margin:6px 0}math{font-size:1.07em}math[display=block]{margin:4px 0}table{border-collapse:collapse;width:100%;font-size:14px;margin:12px 0 20px}th{text-align:left;color:#3a5067;font-size:12px;text-transform:uppercase;letter-spacing:.04em;background:#e8eef3}th,td{border-bottom:1px solid var(--line);padding:11px 12px;vertical-align:top}td:first-child{font-weight:650}.tablewrap{overflow:auto;border:1px solid var(--line);border-radius:9px;background:white}.tablewrap table{margin:0}.stack{display:grid;gap:12px}.flow{display:grid;grid-template-columns:repeat(5,minmax(0,1fr));gap:10px;margin:19px 0}.flow div{background:#fff;border:1px solid #c9d8e4;border-radius:8px;padding:13px;font-size:13px;position:relative}.flow strong{display:block;color:var(--blue);font-size:14px;margin-bottom:5px}.flow div:not(:last-child):after{content:'→';position:absolute;right:-13px;top:38%;z-index:1;font-size:19px;color:#32567b}.pillline{display:flex;gap:8px;flex-wrap:wrap;margin:10px 0}.twocol{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:17px}ul{padding-left:21px}li{margin:6px 0}.chronology{border-left:2px solid #c0cfdb;margin:18px 0;padding-left:22px}.chronology p{position:relative}.chronology p:before{position:absolute;content:'';width:9px;height:9px;border-radius:100%;background:var(--blue);left:-27.5px;top:8px}.source{margin:12px 0;border:1px solid #ccd7e1;border-radius:9px;background:#fff;min-width:0}.source summary{padding:12px 15px;cursor:pointer;font-size:14px;font-weight:700;overflow-wrap:anywhere;background:#edf3f7}.source .source-head{padding:12px 15px;font-size:12px;color:var(--muted)}.source pre{background:#111c2b;color:#e6edf5;font:12px/1.7 ui-monospace,Consolas,monospace;margin:0;max-height:440px;overflow:auto;tab-size:2;padding:16px;white-space:pre;max-width:100%}.source .line{display:block;min-width:max-content}.source .no{display:inline-block;color:#8ba1b7;width:3.6em;text-align:right;padding-right:1em;user-select:none}.source .line:target{background:#5b4c20}.source .download{display:inline-block;padding:7px 10px;border:1px solid #b4c7d9;border-radius:5px;background:#fff;margin:8px 0;color:#163e64}.receipt{font-size:12px;overflow-wrap:anywhere}footer{border-top:1px solid var(--line);margin-top:40px;padding-top:16px;font-size:12px;color:var(--muted)}.skip{position:absolute;left:-9999px}.skip:focus{left:10px;top:10px;background:#fff;padding:10px}.status-banner{background:#fff3db;border:1px solid #d7b264;border-radius:9px;padding:16px;margin:18px 0}.status-banner.final{background:#e6f2eb;border-color:#8db69d}.source-search-note{color:var(--muted);font-size:13px}.source-list{min-width:0}.nowrap{white-space:nowrap}details.more{background:#fff;border:1px solid var(--line);border-radius:9px;margin:14px 0}details.more>summary{padding:13px 16px;cursor:pointer;color:var(--blue);font-weight:700}details.more>.inside{padding:0 18px 15px}
@media(max-width:720px){main{padding:21px 15px 45px;overflow-x:clip}.cards,.twocol{grid-template-columns:1fr}.card{padding:17px}.cards{gap:10px}.card strong{font-size:20px}h2{font-size:23px;margin-top:35px}.lead{font-size:17px}.finding,.panel{padding:16px}.flow{grid-template-columns:1fr;gap:14px}.flow div:not(:last-child):after{content:'↓';top:auto;bottom:-21px;left:48%;right:auto}.tablewrap{font-size:13px}th,td{padding:9px 10px}.source pre{font-size:11px;max-height:360px}.toc{gap:8px 15px;padding:12px}.formula math{font-size:1em}}
@media print{body{background:white}main{max-width:none;padding:0}details.source{display:none}.toc{display:none}.cards{grid-template-columns:repeat(3,1fr)}a{color:inherit}.finding,.panel{break-inside:avoid}h2{break-after:avoid}.formula{overflow:visible}}
"""


SCRIPT = r"""
function openSourceTarget(){const id=decodeURIComponent(location.hash.slice(1));if(!id)return;const el=document.getElementById(id);if(!el)return;const details=el.closest('details');if(details)details.open=true;requestAnimationFrame(()=>el.scrollIntoView({block:'center'}));}
addEventListener('hashchange',openSourceTarget);addEventListener('DOMContentLoaded',openSourceTarget);
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repository', type=Path, required=True)
    parser.add_argument('--evidence-root', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--refresh', type=Path, help='Optional reviewed final metadata; never changes mathematical statements')
    parser.add_argument('--built-at', help='Fixed ISO-8601 timestamp for exact report regeneration')
    parser.add_argument('--primary-root', type=Path, help='Relocated primary PDF/TeX files, keyed by exact basename and hash')
    args = parser.parse_args()
    repo, evidence = args.repository.resolve(), args.evidence_root.resolve()
    source_root = repo / 'Solutions/ButheRepair.v1'
    refresh = load(args.refresh) if args.refresh else {}
    final = bool(refresh.get('final', False))
    source_entries = []
    by_path = {}
    provenance={}

    def track(kind,logical,path,data=None):
        path=path.resolve()
        data=path.read_bytes()if data is None else data
        record={'kind':kind,'logical_path':logical,'sha256':sha(data),'bytes':len(data),
                'actual_path':path}
        if kind=='pinned_primary':
            record['distribution']='External pinned paper PDF/TeX or thesis: fetch or supply matching local bytes; not shipped in the focused source bundle.'
        key=(kind,logical)
        if key in provenance:
            require(provenance[key]['sha256']==record['sha256'],'Renderer input changed while reading: '+logical)
        provenance[key]=record

    def evidence_json(relative):
        path=evidence/relative
        track('evidence',relative,path)
        return load(path)

    if args.refresh:
        track('reviewed_refresh','reviewed-report-refresh.json',args.refresh)

    def source(path, declaration=None, label=None):
        path = path if isinstance(path, Path) else source_root / path
        path = path.resolve()
        require(path.is_relative_to(repo), 'Only publishable repository source may be embedded')
        if path not in by_path:
            data = path.read_bytes()
            text = data.decode('utf-8')
            track('repository_source',str(path.relative_to(repo)),path,data)
            key = 'source-' + str(len(source_entries)+1)
            entry = {'id': key, 'relative': str(path.relative_to(repo)), 'data': data,
                     'sha256': sha(data), 'text': text, 'lines': text.splitlines()}
            source_entries.append(entry)
            by_path[path] = entry
        entry = by_path[path]
        line = None
        if declaration:
            hits = [i for i, text in enumerate(entry['lines'], 1)
                    if re.search(r'\b(?:theorem|def|lemma|structure)\s+' + re.escape(declaration) + r'\b', text)]
            require(len(hits) == 1, 'Ambiguous or absent declaration: ' + str(path) + ' ' + declaration)
            line = hits[0]
        target = entry['id'] + ('-L'+str(line) if line else '')
        text = label or declaration or path.name
        return '<a href="#' + target + '"><code class="name">' + esc(text) + '</code></a>'

    receipts = []
    receipt_ids={}
    def receipt(relative, label=None, optional=False):
        p = evidence / relative
        if not p.exists():
            require(optional, 'Required evidence missing: ' + relative)
            return '<span class="badge warn">pending receipt</span>'
        data = p.read_bytes()
        obj = json.loads(data)
        track('evidence',relative,p,data)
        if relative in receipt_ids:
            return '<a href="#receipt-'+str(receipt_ids[relative])+'">'+esc(label or Path(relative).parent.name)+'</a>'
        receipts.append({'relative': relative, 'sha256': sha(data), 'status': obj.get('status', 'recorded'),
                         'label': label or relative, 'data': data})
        receipt_ids[relative]=len(receipts)
        return '<a href="#receipt-' + str(len(receipts)) + '">' + esc(label or Path(relative).parent.name) + '</a>'

    def cite(url, locator, title):
        return '<a href="' + esc(url, quote=True) + '">' + esc(title + ' — ' + locator) + '</a>'

    def finding(title, code, paper, displayed, impact, level='good', *, specification):
        return ('<article class="finding ' + level + '"><h3>' + title + '</h3>'
                '<p class="label">Actual Lean interface</p><p>' + code + '</p>'
                '<p class="small">No standalone Blueprint label is assigned to this card in this IEANTN checkout. Its mathematical specification is '+specification+'. The proof source linked above supplies the corresponding verified implementation.</p>'
                '<p class="label">Named primary source</p><p>' + paper + '</p>' + displayed +
                '<p class="label">Concrete consequence</p><p>' + impact + '</p></article>')

    original = repo/'IEANTN/Nodes/Buthe/v1/Conclusions.lean'
    numerics = repo/'IEANTN/Nodes/ButheNumerics/v1/Conclusions.lean'
    six = evidence_json('sources/PRIMARY_SIX_PAPER_VERSION_INDEX_v2.json')
    for item in six['rows']:
        for obj in item['source_files']:
            recorded = Path(obj['file'])
            candidates = [evidence/'sources/primary'/recorded.name, recorded]
            if args.primary_root:
                candidates.insert(0,args.primary_root/recorded.name)
            matched=[p for p in candidates if p.is_file()and sha(p.read_bytes())==obj['sha256']]
            require(matched,'Pinned primary source unavailable or changed: '+recorded.name)
            track('pinned_primary','sources/primary/'+recorded.name,matched[0])
    hi = evidence_json('analytic/highrange-recovery-v2/HIGH_RANGE_COMPUTATION_LEDGER_v3.json')
    thesis=hi['primary_sources']['thesis']
    thesis_candidates=[evidence/'analytic/highrange-originals-v1/dnb-thesis/3973.pdf',
                       evidence/'sources/primary/3973.pdf',Path(thesis['file'])]
    if args.primary_root:thesis_candidates.insert(0,args.primary_root/'3973.pdf')
    thesis_matches=[p for p in thesis_candidates if p.is_file()and sha(p.read_bytes())==thesis['sha256']]
    require(thesis_matches,'Recovered thesis source pin unavailable')
    track('pinned_primary','sources/primary/3973.pdf',thesis_matches[0])
    log_result = evidence_json('analytic/LOG_SOURCE_FIRST_PV_FINAL_v1.json')
    packed = evidence_json('analytic/packed-full-grid-v1-work/RESULT.json')
    require(log_result['status']=='COMPLETE_SOURCE_FIRST_ENDPOINT_LOG_WITH_EXPLICIT_PLATFORM_BOUNDARY',
            'Source-first endpoint-log component is incomplete')
    require(packed['fact_count']==13398 and packed['module_count']==105 and packed['status'].startswith('PASS_'),
            'Packed numerical bank is incomplete')
    exact_budget = evidence_json('sources/fan-exact-budget-modes-work-v1/RESULT.json')
    require(exact_budget['status'].startswith('PASS_EXACT_RATIONAL'), 'Exact Phi budget lacks completed receipt')
    psi_only_result = evidence_json('sources/fan-psi-only-modes-work-v1/RESULT.json')
    require(psi_only_result['status'].startswith('PASS_PSI_ONLY_ACTUAL_PHI'),
            'The reduced-input actual Phi variant lacks completed verification')
    graph = evidence_json('integration/INTEGER_IMPORT_FANOUT_v1.json')
    require(len(graph['direct']) == 2 and len(graph['transitive']) == 9, 'Integer fanout changed')
    app_path = evidence/refresh.get('application_receipt', 'finite/clean-all-work-v2/RESULT.json')
    app = evidence_json(str(app_path.relative_to(evidence)))if app_path.exists()else None
    if app:
        require(app['status']=='PASS_FRESH_SOURCE_COLD_APPLICATION_ROOTS_AND_NUMERICAL_REPRODUCTION',
                'Application proof/reproduction receipt is incomplete')
    if refresh.get('application_manifest'):
        manifest_path=repo/refresh['application_manifest']
        manifest=load(manifest_path)
        track('compilation_manifest',refresh['application_manifest'],manifest_path)
        require(app is not None and sha(manifest_path.read_bytes())==app['manifest_sha256'],
                'Final compilation manifest does not match accepted application receipt')
        accepted_rows={r['module']:r for r in app['rows']}
        require(set(accepted_rows)=={r['module']for r in manifest['sources']},
                'Final compilation source identities differ')
        for record in manifest['sources']:
            path=(repo/record['file']).resolve()
            require(path.is_relative_to(repo)and sha(path.read_bytes())==record['sha256']
                    and accepted_rows[record['module']]['source_sha256']==record['sha256'],
                    'Accepted source/hash association changed: '+record['module'])
            track('repository_source',record['file'],path)
            provenance[('repository_source',record['file'])]['compilation_role']=record.get('role','proof-application')
        for record in manifest['compile_time_source_assets']:
            path=(repo/record['file']).resolve()
            require(path.is_relative_to(repo)and sha(path.read_bytes())==record['sha256'],
                    'Preserved compile-time source asset changed')
            track('compile_time_source_asset',record['file'],path)
    progress_path = evidence/'finite/clean-all-work-v2/PROGRESS.json'
    progress = evidence_json(str(progress_path.relative_to(evidence)))if progress_path.exists()and not app else {}
    if final:
        require(app is not None, 'Final report requires completed application receipt')
        require(refresh.get('canonical_status') and refresh.get('local_commit'), 'Final report requires canonical/commit refresh')
        require(refresh.get('final_receipts'), 'Final report requires actual canonical/audit receipts')
        for relative in refresh['final_receipts']:
            candidate = evidence/relative
            require(candidate.is_file() and str(evidence_json(relative).get('status','')).startswith(('PASS','COMPLETE')),
                    'Canonical/audit receipt is missing or incomplete: '+relative)
    try:
        branch = subprocess.check_output(['git','-C',str(repo),'branch','--show-current'],text=True).strip()
        head = subprocess.check_output(['git','-C',str(repo),'rev-parse','HEAD'],text=True).strip()
    except subprocess.CalledProcessError as error:
        raise ValueError('Repository identity unavailable') from error
    built = args.built_at or datetime.now(timezone.utc).isoformat(timespec='seconds')
    require(datetime.fromisoformat(built).tzinfo is not None,'Report timestamp must include its timezone')
    font_root = Path(__file__).resolve().parent/'fonts'
    font = (font_root/'STIXTwoMath-Regular.otf').read_bytes()
    font_license = (font_root/'OFL.txt').read_text()
    track('report_asset','reports/fonts/STIXTwoMath-Regular.otf',font_root/'STIXTwoMath-Regular.otf',font)
    track('report_asset','reports/fonts/OFL.txt',font_root/'OFL.txt')
    track('report_asset','reports/fonts/SOURCE.json',font_root/'SOURCE.json')
    track('renderer','reports/build_report.py',Path(__file__))
    require(sha(font)=='3a5f3f26f40d5698b3c62dd085d48d6663696a3f80825aab8b553d5097518e8c','Pinned offline math font differs')
    require(sha((font_root/'OFL.txt').read_bytes())=='0c8825913b60d858aacdb33c4ca6660a7d64b0d6464702efbb19313f5765861a','Offline font license differs')
    font_css='@font-face{font-family:ReportMath;src:url(data:font/otf;base64,'+base64.b64encode(font).decode()+') format("opentype");font-weight:normal;font-style:normal;font-display:block}math{font-family:ReportMath,math}'
    buthe_url = 'https://www.ams.org/journals/mcom/2018-87-312/S0025-5718-2017-03264-6/S0025-5718-2017-03264-6.pdf'
    ln_url = 'https://arxiv.org/pdf/2312.05628v4'
    ax_url = 'https://math.colgate.edu/~integers/s52/s52.pdf'
    primary_fetch = evidence_json('sources/PRIMARY_FETCH_v1.json')
    fetched_urls = {r['id']:r['url'] for r in primary_fetch['rows']}
    fp_url = fetched_urls['fan-pomerance-published']
    lp_url = fetched_urls['lichtman-pomerance-author']
    bk_url = 'https://arxiv.org/pdf/2002.11068v2'
    parts = []
    add = parts.append
    add('<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><meta name="color-scheme" content="light"><title>Büthe repair — source-first verification and theorem-network propagation</title><style>'+STYLE+font_css+'</style></head><body><a class="skip" href="#results">Skip to proved results</a><main>')
    add('<header><div class="eyebrow">IEANTN · local research study · 30 November 2026</div><h1>A source-first repair of Büthe’s θ bound</h1><p class="lead">An exact real counterexample led to a corrected finite bound, a sharp onset and coefficient, and four selected downstream repairs. Three actual C programs are connected to Lean execution proofs; the original high-range computation remains a named literature boundary.</p></header>')
    if final:
        add('<div class="status-banner final"><strong>Completed local study.</strong> '+esc(refresh.get('status_note','The selected application proofs, numerical reproduction and local integration are recorded below.'))+' Official external Comparator acceptance is not claimed.</div>')
    else:
        completed = progress.get('completed','?')
        replay_note = ('The 503-module source-cold base replay and reduced-input Φ addendum have completed. Final canonical/combined closure, local commit and evidence-bundle refresh remain pending.' if app else 'The final source-cold '+esc(str(completed))+'/503 application replay, canonical registration, local commit and evidence-bundle refresh are still pending.')
        add('<div class="status-banner"><strong>Draft research report.</strong> Completed mathematical components and source proofs are reported below. '+replay_note+' This draft does not convert pending steps into successes.</div>')
    add('<div class="cards"><div class="card"><span class="badge good">proved finite result</span><strong>Every real point through 10⁷</strong><p>Coefficient 1.95 from 1427; signed lower coefficient 0.05 from 1000.</p></div><div class="card"><span class="badge good">proved propagation</span><strong>Four selected consumers</strong><p>Lee–Nosal, Axler, Lichtman–Pomerance, and the actual real Fan–Pomerance iteration.</p></div><div class="card"><span class="badge warn">explicit remaining inputs</span><strong>Conditional through 10¹⁹</strong><p>Published ψ and, for some joins, Table 1 remain explicit mathematical hypotheses.</p></div></div>')
    add('<nav class="toc" aria-label="Report sections"><a href="#failure">Counterexample</a><a href="#results">Results</a><a href="#pv">Source verification</a><a href="#consumers">Four consumers</a><a href="#network">Network reuse</a><a href="#evidence">Evidence and resources</a><a href="#limits">Original computation</a><a href="#sources">Six sources</a><a href="#inspection">Inspect code</a></nav>')

    add('<section id="failure"><h2>1. The real-endpoint failure</h2>')
    original_code = source(original,'theorem_2_theta','Buthe.v1.theorem_2_theta')+'; replacement witness: '+source('integration/ThetaExactFinite.lean','source_counterexample')
    original_formula = formula(row(DX,mo('≤'),mn('1.95'),SQ,mo(','),mn(1423),mo('≤'),X,mo('≤'),sup(mn(10),mn(19))))
    witness = formula(row(X,mo('='),frac(mn(2853),mn(2)),mo('='),mn('1426.5')))
    witness += formula(multiline(row(DX,mo('≥'),mn('73.677070552')),row(mn('73.677070552'),mo('>'),mn('73.6515'),mo('>'),mn('1.95'),SQ)))
    add(finding('A published all-real input is false',original_code,cite(buthe_url+'#page=2','Theorem 2, equation (1.6), printed p. 1992','Büthe (2018)')+' states:',original_formula+witness,'The source-linked upper enclosure θ(1426) ≤ 1352.822929448, constancy before the next prime 1427, and √1426.5 &lt; 37.77 prove the strict failure. A separate kernel-only counterexample was also independently rebuilt. This refutes the displayed all-real statement, not every restricted use of it and not all of any downstream paper. The original implementation cause is unknown; the witness does not establish ignored rounding.', 'bad', specification=source(original,'theorem_2_theta','Buthe.v1.theorem_2_theta')))
    add('</section><section id="results"><h2>2. Corrected all-real results</h2><p>All finite statements below use the replacement C source providers and proved mathematical postprocessing. They concern closed real domains, not just integer samples.</p>')
    add('<div class="tablewrap"><table><thead><tr><th>Result</th><th>Exact domain and statement</th><th>Lean proof</th></tr></thead><tbody>')
    rows = [
        ('Upper deficit',formula(row(DX,mo('≤'),mn('1.95'),SQ))+ '<p>1427 ≤ x ≤ 10⁷.</p>',source('integration/ThetaFinite.lean','theta_upper_195')),
        ('Positive deficit',formula(row(mn('0.05'),SQ,mo('≤'),DX))+'<p>1000 ≤ x ≤ 10⁷.</p>',source('integration/ThetaFinite.lean','theta_lower_005')),
        ('Exact least onset','<p>1427 works for coefficient 1.95; every smaller real onset admits a counterexample before 1427.</p>',source('integration/ThetaFinite.lean','least_onset')),
        ('Exact least coefficient',formula(row(mi('R'),mo('='),RP))+'<p>For the original onset 1423, on [1423,10⁷].</p>',source('integration/ThetaFinite.lean','exact_optimum')),
        ('Strict numerical bracket',formula(row(mn('1.963621'),mo('<'),mi('R'),mo('<'),mn('1.9636265'))),source('integration/ThetaExactFinite.lean','optimum_bracket'))]
    for a,b,c in rows:add('<tr><td>'+a+'</td><td>'+b+'</td><td>'+c+'</td></tr>')
    add('</tbody></table></div>')
    add('<p>The source’s separate '+cite(buthe_url+'#page=2','Theorem 2, equation (1.7), printed p. 1992','Büthe')+' is strict on the larger domain 1 ≤ x ≤ 10¹⁹. The new finite lower bound above is a sufficient <em>nonstrict restriction starting at 1000</em>; it is not presented as a new proof of that entire original statement.</p>'+formula(row(DX,mo('>'),mn('0.05'),SQ,mt(' in source (1.7), 1 ≤ x ≤ 10¹⁹'))))
    add('<p>The coefficient R is a <strong>nonattained supremum at 1427 from the left</strong>. The strict inequality holds at every individual point; no smaller uniform coefficient works. At the prime itself θ jumps, so the extremum must not be assigned to θ(1427).</p>'+formula(row(DX,mo('<'),mi('R'),SQ,mt(' for every '),mn(1423),mo('≤'),X,mo('≤'),sup(mn(10),mn(7)))))
    add('<h3>What changes at 10¹⁹?</h3><p>The finite proof joins to explicit published ψ inputs. Calling a join “table-free” means it does not take the separate Table 1 contract; it does not make the global ψ computation source-verified.</p>')
    add('<div class="tablewrap"><table><thead><tr><th>Conditional result through 10¹⁹</th><th>Additional inputs</th></tr></thead><tbody><tr><td>1.95 from 1427; exact least onset</td><td>eq. (6.2) + global ψ band + Table 1</td></tr><tr><td>0.05 from 1000; exact R from 1423</td><td>eq. (6.2) + global ψ band; no separate Table 1</td></tr><tr><td>New θ ≤ x from 1000; prime-left 2.1 for primes &gt;1000</td><td>global ψ band only; no explicit eq. (6.2) or Table 1</td></tr><tr><td>Lee–Nosal finite θ bridge</td><td>global ψ band only</td></tr></tbody></table></div>')
    add('<div class="panel"><h3>The actual remaining numerical contracts</h3><p>'+source(numerics,'eq_6_2','ButheNumerics.v1.eq_6_2')+': '+cite(buthe_url+'#page=14','equation (6.2), printed p. 2004','Büthe')+'</p>'+formula(row(mn('−0.8'),mo('≤'),frac(row(X,mo('−'),PS),SQ),mo('≤'),mn('0.81'),mt(' on [100, 5·10¹⁰]')))+'<p>'+source(original,'theorem_2_psi','Buthe.v1.theorem_2_psi')+': '+cite(buthe_url+'#page=2','Theorem 2, equation (1.5), printed p. 1992','Büthe')+'</p>'+formula(row(mo('|'),X,mo('−'),PS,mo('|'),mo('≤'),mn('0.94'),SQ,mt(' on 11 < x ≤ 10¹⁹')))+'<p>'+source(original,'table_1_interval_bounds','Buthe.v1.table_1_interval_bounds')+': '+cite(buthe_url+'#page=15','Table 1, printed p. 2005','Büthe')+', signed dyadic interval bounds. This is separate from equation (6.2).</p></div>')
    add('<p>The sharper signed ψ-to-θ reconstruction gives normalized upper coefficient 1.905591 on [10⁷,5·10¹⁰]. A separate table-free tail cap 1.96 is below R and closes the exact-coefficient join. '+source('analytic/ButheAnalyticTransfer.lean','finite_analytic_caps')+'; '+source('analytic/ButheTail196.lean','theta_abs_196_without_table')+'; '+source('integration/ThetaGlobal.lean','exact_optimum')+'.</p></section>')

    add('<section id="pv"><h2>3. What “source-first PV” means here</h2><p>The project verifies three actual replacement C numerical programs. The model-to-program correspondence and arithmetic proofs are consumed by their numerical APIs and then by θ. Ordinary kernel evaluation of a certificate alone is not called PV.</p>')
    add('<div class="flow" role="img" aria-label="Actual C source to independent syntax, checked execution, numerical mathematical contract and final theorem"><div><strong>Actual C bytes</strong>Frozen source hashes</div><div><strong>Independent syntax</strong>Supported grammar and AST correspondence</div><div><strong>Checked execution</strong>Word operations, scopes, loops, calls</div><div><strong>Program correctness</strong>Exact outputs and real enclosures</div><div><strong>ANT consumer</strong>Finite θ, then selected descendants</div></div>')
    add('<div class="tablewrap"><table><thead><tr><th>Actual C program</th><th>Algorithm and proved role</th><th>Source-linked interface</th></tr></thead><tbody>')
    add('<tr><td>'+source('pv/buthe_theta_cells.c')+'<p class="small">'+source('pv/lean/ButheThetaAST.lean',label='AST')+' · '+source('pv/lean/ButheThetaSource.lean',label='correspondence')+' · '+source('pv/lean/ButheThetaExecution.lean',label='execution')+'</p></td><td>Unchanged 12,000-cutoff replacement program: prime-power classification, fourteen-term integer logarithms, retained prime counts and θ prefix words; 126 checked execution chunks.</td><td>'+source('pv/lean/ButheThetaSourceAPI.lean','actual_output')+'</td></tr>')
    add('<tr><td>'+source('pv/moments/prime_block_moment.c')+'<p class="small">'+source('pv/moments/lean/ButheMomentAST.lean',label='AST')+' · '+source('pv/moments/lean/ButheMomentSource.lean',label='correspondence')+' · '+source('pv/moments/lean/ButheMomentExecution.lean',label='execution')+'</p></td><td>Boolean trial division; count C and first moment M in a guarded block of length at most 1024. Returns C·10¹⁴ + M, with proved unique decoding and uint64 safety.</td><td>'+source('pv/moments/lean/ButheMomentSourceAPI.lean','source_moments')+'</td></tr>')
    add('<tr><td>'+source('pv/logs/endpoint_log_lower.c')+'<p class="small">'+source('pv/logs/lean/ButheLogAST.lean',label='AST')+' · '+source('pv/logs/lean/ButheLogSource.lean',label='correspondence')+' · '+source('pv/logs/lean/ButheLogExecution.lean',label='execution')+'</p></td><td>Same fourteen-term logarithm helper bodies, now proved for every integer 2 ≤ n ≤ 10⁷. A/10⁹ ≤ log n ≤ (A+1536)/10⁹; binary scaling has at most 23 levels.</td><td>'+source('pv/logs/lean/ButheLogSourceAPI.lean','source_log_word_of_eq')+'</td></tr></tbody></table></div>')
    add('<p>The source generator is an untrusted candidate producer. Acceptance uses an independently specified supported grammar, then ordinary AST execution proofs. The general relational proof view is proved adequate to the unchanged fuel interpreter; it has no application-name execution shortcut. Each arithmetic operation discharges its domain and word bound. '+source('pv/moments/lean/ButheMomentRelational.lean','derivation_adequate')+'; '+source('pv/moments/lean/ButheMomentCorrect.lean')+'; '+source('pv/logs/lean/ButheLogBinary.lean')+'.</p>')
    add('<h3>What remains kernel postprocessing or an unverified harness?</h3><p>The frozen grid contains <strong>13,398 blocks</strong>, covering 12001 through 10000000 without a gap. Packed prime-count/first-moment evaluations and endpoint words are proved with ordinary kernel reduction. General source-correctness theorems then connect those exact words to the C outputs. Log chords give lower θ increments, tangents give upper increments, and proved cell geometry handles every real point. '+source('integration/ThetaLogChord.lean')+'; '+source('integration/ThetaBlockSource.lean')+'; '+source('integration/ThetaBlockChain.lean')+'.</p>')
    add('<p>The grid-search program '+source('numerical/discover_theta_grid.c')+' and external replay adapter '+source('pv/moments/replay_grid.c')+' are <strong>unverified producers/IO harnesses</strong>. Their successful runs do not become premises. The mathematical output words and every transported cell must pass Lean; the harness only supplies supplementary physical-run association evidence.</p>')
    add('<p>Applying the scalar-C model to compiled binaries trusts the documented uint64/ABI behavior, the pinned C compiler, runtime and OS/file association, and hardware. Lean’s kernel and pinned generic library artifacts are trusted. This is not a verified C compiler, a formalization of the whole C standard, or a proof of every external IO routine. No application success/output is assumed as a platform fact.</p>')
    add('<div class="note">The selected theorem audits permit only propext, Classical.choice and Quot.sound. No native execution axiom, sorry, or refuted θ input is permitted in the selected positive proof chain. Intended Challenge placeholders in the network scaffolding are not accepted application proofs. Local kernel builds and axiom audits are distinct from absent official Comparator receipts.</div></section>')

    add('<section id="consumers"><h2>4. Four actual downstream repairs</h2><p>Each result below has a concrete mathematical consumer. “Four consumers” does not mean four entire papers, every numerical program in IEANTN, or every result in their citation graphs has been re-proved.</p>')
    ln_formula = formula(multiline(row(mo('|'),TH,mo('−'),X,mo('|'),mo('≤'),frac(row(SQ,LX),row(mn(8),mi('π')))),row(mo('×'),par(row(LX,mo('−'),log(LX))))))
    add(finding('Lee–Nosal: the actual finite θ bridge',source('integration/LeeActual.lean','finite_theta_bridge'),cite(ln_url+'#page=2','Theorem 1.2, equation (3), p. 2; proof equation (25), p. 10','Lee–Nosal arXiv v4')+' states the following bound under RH for every x ≥ 2657:',ln_formula,'The new finite bridge proves this exact expression on 2657 ≤ x ≤ 10¹⁹ from the separate global ψ input. It uses actual C-derived absolute caps 1.79, 1.82, 1.90 and 1.95 on [2657,3000), [3000,3200), [3200,3400) and [3400,12000], then an analytic continuation. No RH assumption is needed for this finite conditional lemma; the paper’s RH tail above 10¹⁹ is not re-proved. Its reciprocal-sum threshold 24.4 and inverse-product threshold 24.2 refer to different conclusions, not different source versions.', specification=source(repo/'IEANTN/Nodes/ButheRepair/v1/Conclusions.lean','lee_finite_bridge','ButheRepair.v1.lee_finite_bridge')))
    ax_formula = formula(row(TH,mo('>'),X,mo('−'),frac(row(mn('0.15'),X),sup(LX,mn(3))),mt(', x ≥ 19035709163')))
    ax_interval = formula(row(X,mo('−'),frac(row(mn('0.15'),X),sup(LX,mn(3))),mo('<'),P,mo('≤'),X))
    add(finding('Axler: a restricted prime-interval consumer',source('analytic/ButheAxlerBridge.lean','axler_piecewise')+' and '+source('integration/AxlerPrimeIntervalActual.lean','actual_prime_in_interval'),cite(ax_url+'#page=2','Theorem 1, equation (1.4), p. 2; proof p. 6','Axler, INTEGERS 18 (2018), A52')+' states:',ax_formula,'The reconstructed signed ψ/Table 1 route proves the lower-θ inequality for 22,560,200,000 ≤ x ≤ 10¹⁹. <strong>Our derived consumer</strong> then proves a prime p in:'+ax_interval+'The published proof already uses its stronger equation (2.3) from 29,946,085,320; 34,485,879,392 is only its separate 1.95-based step. The correct published direct-check interval is [19,035,709,163, 29,946,085,320). The new threshold 22,560,200,000 is 24.66394% below the stronger analytic step and leaves a potential uncovered lower interval 67.69597% shorter (exact reduction 7385885320/10910376157). These are interval-length comparisons, not measured runtime or prime-check workload savings. Our conditional transfer has the richer signed ψ/Table 1 inputs; this is not a same-input improvement of the complete published theorem or its onset. The exact three ψ/table inputs remain explicit.', specification=source(repo/'IEANTN/Nodes/ButheRepair/v1/Conclusions.lean','axler_prime_interval','ButheRepair.v1.axler_prime_interval')))
    ax_published_aux = formula(multiline(row(TH,mo('≥'),X,mo('−'),mn('1.81'),SQ,mo('−'),mn('0.8'),sup(X,frac(mn(1),mn(4))),mo('−'),mn('2.07766'),sup(X,frac(mn(1),mn(3)))),row(mn(783674),mo('≤'),X,mo('≤'),mn(5),mo('·'),sup(mn(10),mn(10)))))
    add('<div class="panel"><h3>Axler’s stronger published baseline</h3><p>'+cite(ax_url+'#page=6','equation (2.3) and the proof of Theorem 1, p. 6','Axler')+' states:</p>'+ax_published_aux+'<p>The paper uses this estimate from <strong>29,946,085,320</strong>, then checks primes below that threshold down to <strong>19,035,709,163</strong>. The reconstructed conditional analytic threshold is <strong>22,560,200,000</strong>. Comparing only with 34,485,879,392 would overstate the reduction relative to the paper’s actual direct-check interval.</p></div>')
    w0,w1,F = sub(mi('w'),mn(0)),sub(mi('w'),mn(1)),fun('f',T)
    lp_lower = row(integral(w0,w1,row(par(row(mn(1),mo('−'),frac(mn(1),root(T)))),F)),mo('+'),par(row(w0,mo('−'),fun('θ',w0),mo('−'),mn(2),root(w0))),fun('f',w0))
    lp_upper = row(integral(w0,w1,F),mo('+'),par(row(w0,mo('−'),fun('θ',w0))),fun('f',w0))
    lp_math = '<p>The source assumes f(t)&gt;0, f′(t)&lt;0 and t−2√t&lt;θ(t)≤t throughout [w₀,w₁]. Proposition 2.1 supplies the θ condition on [1427,10¹⁹]. It gives:</p>'+formula(multiline(row(sub(mi('L'),mi('f')),mo('='),integral(w0,w1,row(par(row(mn(1),mo('−'),frac(mn(1),root(T)))),F))),row(mo('+'),par(row(w0,mo('−'),fun('θ',w0),mo('−'),mn(2),root(w0))),fun('f',w0))))+formula(row(sub(mi('L'),mi('f')),mo('≤'),summation(row(mt('p prime'),mo(','),w0,mo('<'),P,mo('≤'),w1),row(fun('f',P),log(P))),mo('≤'),sub(mi('U'),mi('f'))))+formula(row(sub(mi('U'),mi('f')),mo('='),lp_upper))
    lp_math += '<p>Its actual saddle observable is:</p>'+formula(row(sub(mi('σ'),mn(1)),par(row(mi('α'),mo(','),Y)),mo('='),summation(row(mt('p prime'),mo(','),P,mo('≤'),Y),frac(log(P),row(sup(P,mi('α')),mo('−'),mn(1))))))
    add(finding('Lichtman–Pomerance: retained prefix words improve real observables',source('consumers/LichtmanPomeranceActual.lean','source_weighted_2000_2100')+', '+source('consumers/LichtmanPomeranceActual.lean','source_sigma1_half_2000_2100')+', '+source('consumers/LichtmanPomeranceActual.lean','source_weighted_budget_gain')+', '+source('consumers/LichtmanPomeranceActual.lean','source_sigma1_budget_gain'),cite(lp_url+'#page=15','Section 4.1, Lemma 4.1 and equation (4.1), author PDF pp. 15–16','Lichtman–Pomerance')+' gives:',lp_math,'For (2000,2100], the actual source prefix enclosures yield 0.05084 ≤ Σ log(p)/p ≤ 0.0534 and 2.38 ≤ Σ log(p)/(√p−1) ≤ 2.45. The proved widths are more than 94% and 96% smaller, respectively, than the evaluated source budget formulas, retaining their endpoint allowances and exact integrals. The source calculation is reused; no new global θ premise is assumed. This is a real weighted-sum/saddle-observable improvement, not a recomputation of either large smooth-number example.', specification=source(repo/'IEANTN/Nodes/ButheRepair/v1/Conclusions.lean','lp_weighted_block','ButheRepair.v1.lp_weighted_block')+' and '+source(repo/'IEANTN/Nodes/ButheRepair/v1/Conclusions.lean','lp_sigma1_half_block','ButheRepair.v1.lp_sigma1_half_block')))
    eps = fun('ε',row(Q,mo(','),RR))
    eps_formula = '<p>Here q and r are primes, and every sum below is over primes p:</p>'+formula(multiline(row(eps,mo('='),mo('−'),frac(mn(1),log(Q)),mo('+'),frac(mn(1),log(RR))),row(mo('+'),summation(row(mt('p prime'),mo(','),Q,mo('≤'),P,mo('≤'),RR),frac(mn(1),row(P,log(P)))))))
    eps3 = row(sub(mi('ε'),mn(3)),par(Q))
    fp_math = eps_formula+formula(row(eps3,mo('='),'<munder>'+mi('max')+row(Q,mo('<'),RR,mo('≤'),sup(Q,frac(mn(4),mn(3))))+'</munder>',eps))
    fp_math += formula(row(mn('0.57163'),sup(par(row(mn(1),mo('+'),eps3,log(Q))),mn(5)),mo('<'),mn('0.6')))
    fp_math += formula(row(PHI,mo('<'),frac(row(mn('0.6'),X),LY),mt(', y ≥ 241, y² ≤ x')))
    add(finding('Fan–Pomerance: five proved stages with one fewer explicit input',source('consumers/FanPsiOnly.lean','all_range_equation23')+', '+source('consumers/FanPsiOnly.lean','original_iteration_conclusion')+'; preserved baseline: '+source('consumers/FanPhiIteration.lean','original_iteration_conclusion'),cite(fp_url+'#page=14','Section 6, equations (19)–(23), printed pp. 181–182; prime-left proof p. 183; Theorem 1 p. 171','Fan–Pomerance, JNT 254 (2024)')+' uses the following maximum over prime r and five iteration factors. Lean proves the sufficient pairwise budget, also handling the diagonal r=q explicitly:',fp_math,'The original prime-left invocation of 1.95 fails at q=1427, since q−θ(q−)=R√q. The repaired 2.1 prime-left envelope suffices. Small prime pairs are covered by a complete finite calculation; the large endpoint branch uses the named BKLNW input. The completed stronger variant requires only the global ψ band, BKLNW, the original base input and the original large-u input—four named roots instead of the baseline five. Its type and proof-value closures exclude the explicit eq. (6.2) premise. The result is the actual positive-integer rough count Φ, identified with IEANTN.roughPrimeCount, with all five real Buchstab steps, cutoffs and one-sided endpoints proved. Small y&lt;241 and the rest of the paper are outside this proved branch.', specification=source(repo/'IEANTN/Nodes/ButheRepair/v1/Conclusions.lean','fan_rough_241','ButheRepair.v1.fan_rough_241')+', '+source(repo/'IEANTN/Nodes/ButheRepair/v1/Conclusions.lean','fan_epsilon_budget','ButheRepair.v1.fan_epsilon_budget')+' and '+source(repo/'IEANTN/Nodes/ButheRepair/v1/Conclusions.lean','fan_rough_from_budget','ButheRepair.v1.fan_rough_from_budget')))
    add('<div class="panel"><h3>A stronger limited-u conclusion</h3><p>'+source('consumers/FanPsiOnly.lean','phi_le_exact_budget')+' and '+source('consumers/FanPsiOnly.lean','phi_lt_decimal')+' prove:</p>'+formula(multiline(row(sub(mi('c'),mn(8)),mo('='),mn('0.57163'),sup(frac(mn(104),mn(103)),mn(5))),row(sub(mi('c'),mn(8)),mo('='),frac(mn(21733603081216),mn(36227314821875)),mo('<'),mn('0.599924'))))+formula(row(PHI,mo('≤'),frac(row(sub(mi('c'),mn(8)),X),LY),mo('<'),frac(row(mn('0.599924'),X),LY)))+'<p>Domain: y ≥ 241 and y² ≤ x &lt; y⁸ (equivalently 2 ≤ u &lt; 8). The reduced-input variant uses only the global ψ band, BKLNW and the original base input, with <strong>no large-u or explicit eq. (6.2) input</strong>. It is not a uniform coefficient below 0.6 for all u, and no optimality claim is made. '+receipt('sources/fan-psi-only-modes-work-v1/RESULT.json','Actual reduced-input three-mode receipt')+'. The completed earlier '+source('consumers/FanExactBudget.lean','phi_le_exact_budget')+' is preserved with its original input list.</p></div>')
    add('<h3>The main backward-contract improvement</h3><p>Fan’s iteration needs the weaker pair of interfaces θ(t)≤t and a prime-left 2.1 allowance. It does not need the tight real coefficient 1.95 everywhere. The new '+source('integration/PsiOnlyTheta.lean','lower_from_global')+' and '+source('integration/PsiOnlyTheta.lean','upper_from_global')+' retain enough prime-power information to derive:</p>'+formula(row(mn('0.06'),SQ,mo('≤'),DX,mt(', 12000 ≤ x ≤ 10¹⁹')))+formula(row(DX,mo('≤'),mn('2.04'),SQ,mt(', 10⁷ ≤ x ≤ 10¹⁹')))+'<p>Both use only the global ψ band. The positive cube-root contribution in ψ−θ pays for the quarter/sixth-root corrections in the lower bound. The all-real upper envelope transfers to the true prime-left limit with 2.04&lt;2.1; no extra logarithm allowance is needed. The actual finite C provider closes the lower range.</p>')
    add('<div class="tablewrap"><table><thead><tr><th>Completed Fan route</th><th>Explicit roots</th></tr></thead><tbody><tr><td>Preserved baseline full Φ</td><td>eq. (6.2), global ψ, BKLNW, base, large-u: five roots</td></tr><tr><td>New full Φ</td><td>global ψ, BKLNW, base, large-u: four roots</td></tr><tr><td>New epsilon/eq. (23) budget</td><td>global ψ and BKLNW only</td></tr><tr><td>New exact c8 below y⁸</td><td>global ψ, BKLNW and base; no large-u</td></tr></tbody></table></div>')
    add('<p>'+source('integration/PsiOnlyAudit.lean')+' and '+source('consumers/FanPsiOnlyAudit.lean')+' inspect <strong>both declaration types and proof values</strong>. They exclude eq. (6.2), FinitePsiBand, Table 1, the refuted θ input, native execution axioms and sorry, and require actual finite/source, prime-left, small-certificate and real-count providers to be consumed. '+receipt('integration/psi-only-work-v1/RESULT.json','Four-root transfer and closure audit')+'; '+receipt('sources/fan-psi-only-modes-work-v1/RESULT.json','Seven-root full composition in all three modes')+'.</p><div class="note">This removes an explicit formal premise, not the original data provenance of the remaining roots. Büthe’s Section 6 derives the global ψ theorem partly from equation (6.2) and Table 1. The global ψ/BKLNW literature inputs remain computationally backed and source-first unclosed here; no independent original data pipeline is claimed.</div>')
    add('<p>The preserved Fan inputs are precise: the base is Φ(x,y) ≤ 0.57163x/log y on y ≥ 241, y² ≤ x &lt; y³ (a weakening of the source’s strict result). The original Section 4 large-u result is strict 0.6 for u ≥ 7.5, y ≥ 241; it is not uniformly 0.5995. For the branch beyond 10¹⁹, BKLNW Corollary 11.2, equation (3.39), p. 16, k=2 gives |θ(x)−x| &lt; 3.965x/log²x for x ≥ 2. These remain named literature roots.</p>')
    add('<div class="note">The summand in ε is 1/(p log p). Abel’s weight is g(t)=1/(t log²t), because the θ measure contributes log p. Substituting 1/(p log²p) for the actual sum changes the statement. '+source('consumers/FanAbelTransfer.lean')+'.</div></section>')

    add('<section id="network"><h2>5. How the network carries the repair</h2><p>IEANTN separates versioned statement objects, declared dependencies, and proofs. A node’s <code>Conclusions.lean</code> defines mathematical propositions; an imported-input bridge is a proved implication; a solution must supply the declared conclusions from the listed inputs. Metadata and fingerprints identify the exact contract. A graph edge or an agent’s completion message alone is not a proof.</p>')
    add('<div class="twocol"><div class="panel"><h3>Backward: ask what is actually needed</h3><p>Lee–Nosal needs an envelope on its real starting interval, not the false 1423 onset. Axler’s selected analytic step needs enough local signed slack. Fan needs a prime-left bound compatible with its weight. Lichtman–Pomerance needs precise prefixes for a local weighted observable. These are different interfaces.</p></div><div class="panel"><h3>Forward: reuse richer proved output</h3><p>The retained C prefixes supply θ endpoints, counts and local absolute bands. The same data feed several consumers. A single uniform 1.95 proposition would discard most of that information; retaining source-linked states and explicit error contracts makes the later reuse possible.</p></div></div>')
    add('<p>A concrete reuse is the prime count 1229 at 10,000. It had already served the 896-per-term θ error budget. The new use proves that the separately listed 1229 distinct verified primes exhaust the entire prime set, from subset inclusion and equal cardinality. It was not “unused everywhere.” '+source('consumers/FanPrimeCountCoverage.lean','actual_prime_count10000')+'; '+source('consumers/FanPrimeCountCoverage.lean','coverage_finset')+'.</p>')
    add('<p>The new Fan proof makes the reusable boundary explicit: '+source('consumers/FanPhiIterationBudget.lean','UniformEpsilonBudget')+' is the prime-pair inequality ε(q,r)log q≤1/103. A producer proves that contract from the numerical literature roots and finite source evidence. The generic '+source('consumers/FanPhiIterationBudget.lean','original_iteration_conclusion')+' proves the real counting result from that budget plus the original base/large-u inputs. A future producer can change without rewriting all five real iteration steps. The baseline proofs remain preserved.</p>')
    add('<h3>Reconnecting the existing integer interface</h3><p>'+source(repo/'IEANTN/Bridges/ButheRepair/ToIntegerInput.lean','theta_upper_integer_of_repair')+' proves the original integer threshold 1423 from the corrected real statement plus the proved coefficient bracket. The missing integers 1423–1426 are handled by exact equal-prefix reasoning; no false all-real input is reused.</p>')
    add('<p>The existing interface feeds <strong>9 transitive declarations, including 2 direct consumers, across 4 versioned nodes</strong>: PrimePopulationFrontier v2/v3 and RHPrimeIndexFrontier v2/v3. This is a reconnection to existing declared dependencies, not nine freshly re-proved downstream theorems. '+source(repo/'IEANTN/Nodes/ButheIntegerInput/v1/Conclusions.lean')+'.</p>')
    add('<details class="more"><summary>Show the exact nine existing declarations</summary><div class="inside"><ul>'+''.join('<li><code>'+esc(n)+'</code></li>' for n in graph['transitive'])+'</ul><p class="small">The fanout census is an import-edge inventory, not a new proof-execution or full source-claim census.</p></div></details>')
    registered_count=len(re.findall(r'^def\s+', (repo/'IEANTN/Nodes/ButheRepair/v1/Conclusions.lean').read_text(),re.M))
    add('<p>The newly authored <strong>one versioned node</strong> '+source(repo/'IEANTN/Nodes/ButheRepair/v1/Conclusions.lean')+' defines '+str(registered_count)+' proposition interfaces, packaging the repaired contracts and selected consumers. The epsilon-budget producer and generic counting consumer are conclusion-level interfaces inside that node, rather than separate versioned graph nodes. The exact '+source('Solution.lean',label='Solution proofs')+' and '+source('integration/CanonicalAudit.lean',label='CanonicalAudit')+' are inspectable below, as are the concrete '+source('integration/FanPsiOnlyCanonical.lean',label='reduced-input Fan adapter')+' and '+source('integration/IntegerActual.lean',label='integer-provider composition')+'.</p>')
    add('<div class="note">'+esc(refresh.get('canonical_status','Draft: canonical solution and final source/audit metadata refresh pending.'))+'</div></section>')

    add('<section id="evidence"><h2>6. Execution evidence and resource limits</h2><p>The campaign uses separate measured RAM and disk admission, with host reserve and owned workspaces. The obsolete 4 GiB cap was not imposed: ordinary proof groups used 64 GiB and four pinned CPUs. Authorization for up to 300 GiB applies only when genuinely available RAM is at least 1 TiB; free disk is a separate test.</p>')
    add('<div class="tablewrap"><table><thead><tr><th>Completed component</th><th>Actual evidence</th><th>Time / measured memory</th></tr></thead><tbody>')
    add('<tr><td>Generic analytic proof closure</td><td>'+receipt('analytic/audit-v1-work/RESULT.json','14 fresh source modules')+'</td><td>102.36 s; selected roots use only standard axioms.</td></tr>')
    add('<tr><td>Packed numerical bank</td><td>'+receipt('analytic/packed-full-grid-v1-work/RESULT.json','13,398 facts / 105 modules')+'</td><td>'+f'{packed["seconds"]:.2f}'+' s; maximum individual process RSS 7,584,652 KiB. Kernel bank alone is not PV.</td></tr>')
    add('<tr><td>Source-first endpoint logarithms</td><td>'+receipt('analytic/LOG_SOURCE_FIRST_PV_FINAL_v1.json','23-module normal/-O/-OO reproduction')+'</td><td>87.38 / 87.65 / 87.84 s; maximum individual RSS 7,217,768 KiB; all object bytes identical.</td></tr>')
    add('<tr><td>Physical moment outputs</td><td>'+receipt('finite/moment-physical-v1/RESULT.json','All 13,398 words at O0/O2/O3/UBSan')+'</td><td>7.292 / 3.993 / 3.243 / 4.019 s; 1704 / 1708 / 1736 / 3412 KiB.</td></tr>')
    add('<tr><td>Actual real Φ iteration / exact c8</td><td>'+receipt('sources/fan-phi-iteration-modes-work-v1/RESULT.json','Baseline count')+'; '+receipt('sources/fan-exact-budget-modes-work-v1/RESULT.json','Baseline exact budget')+'; '+receipt('sources/fan-psi-only-modes-work-v1/RESULT.json','New reduced-input composition')+'</td><td>49.06 / 45.62 / 112.04 s across the three Python modes; the new composition audits seven roots.</td></tr>')
    core_relative='integration/core-full-work-v3/RESULT.json'if(evidence/'integration/core-full-work-v3/RESULT.json').exists()else'integration/core-full-work-v2/RESULT.json'
    core=evidence_json(core_relative)
    add('<tr><td>Core statement/bridge closure</td><td>'+receipt(core_relative,str(len(core['rows']))+' source modules')+'</td><td>'+f'{core["seconds"]:.2f}'+' s; max individual RSS '+f'{core["peak_individual_RSS_KiB"]:,}'+' KiB. Intentional Challenge placeholders are not application proof inputs.</td></tr>')
    canonical_path='integration/final-canonical-work-v1/RESULT.json'
    if(evidence/canonical_path).exists():
        canonical=evidence_json(canonical_path)
        add('<tr><td>18 local canonical conclusions</td><td>'+receipt(canonical_path,'Solution and CanonicalAudit')+'</td><td>Exact generated types, standard axioms, actual source/numerical closure, and no Challenge in the proof environment. Final master append is recorded separately.</td></tr>')
    add('</tbody></table></div>')
    if app:
        app_supervisor = evidence_json('finite/clean-all-state-v2/SUPERVISOR.json')
        max_process_rss = max(r['peak_RSS_KiB'] for r in app['rows'])
        max_sampled_charge = max(int(r['cgroup']['memory.current']) for r in app_supervisor['samples'])
        time_note=('Base guarded run '+f'{app_supervisor["seconds"]:.2f}'+' s; latest same-run append invocation '+f'{app["seconds_this_invocation"]:.2f}'+' s.'if app.get('same_run_fresh_objects_reused_on_append')else'Guarded base-run wall time '+f'{app_supervisor["seconds"]:.2f}'+' s.')
        fixtures=app.get('isolated_statement_type_fixtures',[])
        fixture_note=(' This count separates '+str(app.get('nonfixture_application_modules',app['module_count']-len(fixtures)))+' ordinary application source modules from '+str(len(fixtures))+' isolated statement-type fixture; the fixture is not counted as a proved mathematical claim.'if fixtures else'')
        add('<p><span class="badge good">'+str(app['module_count'])+'-module application receipt</span> '+receipt(str(app_path.relative_to(evidence)),'Source-cold application/append receipt')+' includes all 126 C traces, all 105 packed numerical modules, selected consumers, numerical regeneration and physical replay.'+fixture_note+' The original 503-module base replay is preserved when later roots are appended. '+time_note+' Maximum individual process RSS across the mapped sources '+f'{max_process_rss:,}'+' KiB; sampled base-run cgroup charge '+f'{max_sampled_charge/(2**30):.4f}'+' GiB; current retained output '+f'{app["disk_final_bytes"]:,}'+' logical bytes. The recorded base OOM/kill/high/max counters are zero. '+('The final Solution and closure-audit acceptance is identified in the final integration receipts below.'if final else'The final canonical Solution and closure-audit master append remains a separately tracked gate.')+'</p>')
        if refresh.get('resource_receipts'):
            add('<p>Final resource receipts: '+'; '.join(receipt(p,Path(p).parent.name)for p in refresh['resource_receipts'])+'. These preserve base and append measurements separately; sampled charges are not instantaneous group peaks.</p>')
    else:
        add('<p><span class="badge warn">final application replay pending</span> Actual latest saved progress at this report build: '+esc(str(progress.get('completed','?')))+'/503 source modules. This is progress, not final proof acceptance. The worker environment uses only generic library fallbacks; no old application object bank is accepted as a fresh build.</p>')
    add('<p>Historical failures are retained: a guard stop during an unstable concurrent cache-copy/disk scan; a manually stopped attempt that expanded a whole 12,000-step closed interpreter term; and the first clean application snapshot missing two <code>include_str</code> C assets. Corrected runs preserve the exact source and the earlier evidence. These were setup/reduction failures, not mathematical counterexamples or OOM kills. A malformed kernel-control test was corrected before its accepted rejection checks.</p>')
    add('<p>No actual OOM kill was observed in the completed campaign runs reported here. This does not erase the separately preserved Round 2 OOM outcomes. The host does not expose <code>memory.peak</code>: exact per-process peak RSS and sampled cgroup charge are different measurements and are not substituted for one another.</p>')
    network_path='integration/NETWORK_VERIFICATION_FINAL_v1.json'
    if(evidence/network_path).exists():
        network=evidence_json(network_path)
        require(network['graph_check']['returncode']==network['closure_check']['returncode']==0,
                'Scoped graph or closure check failed')
        add('<p>'+receipt(network_path,'Scoped network verification')+' passes the import graph and closure checks. The original Tools.Hash path generated '+str(network['fingerprints']['conclusions'])+' conclusion fingerprints with all existing fingerprints unchanged. The repository-wide checker still reports '+str(len(network['full_check']['receipt_rows']))+' inherited receipt-origin metadata mismatches, with the exact same set in the unchanged baseline. No workflow receipt or origin was rewritten to force approval. Official Comparator acceptance remains absent.</p>')
    add('<h3>Reproduce rather than trust the report</h3><p>Start with '+source('reproduction/README_FULL_REBUILD.md')+'. Create the pinned generic environment, choose a fresh owned output directory, and run the current master v2 script with the final source map supplied in the bundle. It regenerates numerical sources and source-check assets, compiles the selected consumers, executes physical numerical replays, and records hashes and receipts. Its validated resume route reuses only this same run’s accepted fresh objects; it verifies the numerical and log stages before final acceptance.</p><p>'+source('reproduction/reproduce_all_v2.py')+'; '+source('reproduction/make_generic_context.py')+'; '+source('pv/logs/reproduce_logs.py')+'; '+source('pv/logs/make_context.py')+'; '+source('pv/logs/dependencies.json')+'. The original v1 execution and result remain historical evidence; new clean builds/appends use v2.</p>')
    add('<p>'+receipt('finite/append-v2-cli-tests-v1/RESULT.json','Actual v2 resume rejection controls')+' checks normal, -O and -OO modes: an unaccepted numerical-stage receipt cannot produce proof acceptance. Source/objects/logs from accepted same-run modules are revalidated before reuse, and incomplete attempts are preserved. A complete final map and final append receipt—not only successful argument validation—are required for whole-scope completion.</p>')
    add('<p>Keep source, dependency pins, exact numerical parameters, accepted proof artifacts, indispensable originals and cryptographic receipts. No random seed is used in these deterministic computations. Remove only checked regenerable copies/caches in owned temporary directories after reproduction has succeeded; preserve all original experimental outcomes and source documents.</p>')
    if refresh.get('cleanup_receipt'):
        cleanup=evidence_json(refresh['cleanup_receipt'])
        require(cleanup['accepted_sources_proofs_evidence_baseline_unchanged']is True,
                'Cleanup receipt does not preserve essential evidence')
        add('<p>'+receipt(refresh['cleanup_receipt'],'Verified owned-cache cleanup')+' records removal of '+f'{cleanup["bytes_removed"]:,}'+' bytes from an unused experiment-owned generic cache ('+f'{cleanup["regular_files_removed"]:,}'+' regular files, '+str(cleanup['symlinks_unlinked_without_following'])+' symlinks unlinked without following). The active generic context, accepted proof banks, baseline and original research sources were untouched.</p>')
    add('<div class="note">'+esc(refresh.get('bundle_status','Draft: final downloadable evidence-bundle identity and cleanup receipt pending.'))+'</div></section>')
    if refresh.get('final_receipts'):
        add('<section><h2>Final local integration receipts</h2><p>'+'; '.join(receipt(p,Path(p).parent.name)for p in refresh['final_receipts'])+'. These receipts are checked independently of individual component proof claims.</p></section>')

    add('<section id="limits"><h2>7. What the original high-range reconstruction does—and does not—establish</h2><p>'+source(original,'table_1_interval_bounds')+' and '+source(original,'theorem_2_psi')+' remain explicit numerical literature inputs where named by each proof. '+cite(buthe_url+'#page=14','Section 6, printed p. 2004','Büthe')+' states that zeros through height 10¹¹ at absolute accuracy 2⁻⁶⁴, MPFR and fixed-point arithmetic were used; it separately discusses rounding allowances and direct extremum checks. The '+cite('https://d-nb.info/1080561056/34','thesis Appendix A, pp. 89–92, and ancillary PsiBounds/Readme','Original national-library archive')+' supplies the arithmetic/error discussion and recorded-output descriptions. The preserved thesis PDF hash is <code>'+esc(hi['primary_sources']['thesis']['sha256'])+'</code>.</p>')
    add('<div class="twocol"><div class="panel"><h3>Original evidence actually recovered</h3><p>The national-library archive contains the thesis, its data PDF, and all 35 regular ancillary members: 4 PSB logs, 4 CMP logs, the README, 25 NPiX records and a data PDF. All original bytes are preserved and independently re-extracted.</p><p>31 runs contain 147 logged height sections and 294 CMP point comparisons, with maximum recorded difference 5.25006·10⁻¹². All reported intervals cover their matching dyadic table intervals.</p></div><div class="panel"><h3>Concrete external-input barrier</h3><p>The archive does not contain <code>psi-bounds6</code>/<code>psb-check</code> source, the 31 referenced <code>.zsm</code> files, or sufficient original zero-enclosure/completeness data. PSB/CMP are output logs, not independently sufficient certificates.</p><p>The final run records height 81,578,947,368; 13 height sections, 26 batches and 289,367,040,451 coefficient slots. These are recorded coefficients, not a verified census of zeros.</p></div></div>')
    add('<p>The paper/thesis use (x−ψ(x))/√x; the ancillary README reverses that written sign. The named mathematical contract agrees with Lean. Actual producer orientation remains unresolved without its source.</p><p>The final PSB bounds are numerically consistent with an <em>already incorporated</em> interpolation error allowance. The explicit candidate aggregation matches all 31 runs within 0.0000017582897 display residual. This is an arithmetic-consistency inference, not proof of implemented postprocessing or outward rounding. Calling the values raw/unrounded, or adding another uniform 0.016, is unsupported.</p>')
    add('<p>At a hypothetical 16 bytes per coefficient slot the complete payload is 4.63 TB, exceeding the 300 GiB scratch allowance. A 2²⁴-slot streaming chunk is 256 MiB; the largest logged 12.5-billion-slot batch would be 200 GB before other buffers. These arithmetic scenarios show why streaming is needed, not that the unrecovered codec or formal replay cost is established.</p>')
    add('<p>Completion still requires source/AST/execution correctness for the original producer, zero interval and completeness/criticality/multiplicity proofs, checked overflow and higher-order error bounds, full grid/interpolation and truncation/smoothing proofs, and consumption of those outputs by the exact Lean input statements. Public alternative zero sources were investigated and their insufficient ranges recorded; none was promoted to a premise. Publisher fetch failures are not evidence of source absence.</p>')
    add('<p>A separate independent long-double diagnostic checks both integer sides and correct prime-power multiplicities through 10⁷. It found no violation of the asymmetric ψ band or ±0.94. That approximate 0.48 s / 40,768 KiB diagnostic is <strong>not</strong> certified interval computation, Lean proof or source-first PV, and proves nothing about the untested remainder to 5·10¹⁰. '+receipt('analytic/psi-lowrange-diagnostic-v1-work/RESULT.json','Diagnostic receipt')+'.</p>')
    add('<p>'+receipt('analytic/highrange-recovery-v2/FINAL_ORIGINAL_AUDIT_normal_v3.json','Complete bounded original-computation provenance receipt')+' records the preserved 35-member identities, exact missing inputs, tested recovery scripts, and executable next steps. This barrier is stated openly rather than replaced by a numerical assertion.</p></section>')

    add('<section id="sources"><h2>8. Primary-source chronology and six-paper ledger</h2><div class="chronology"><p><strong>Start from the actual contract.</strong> The pinned baseline is a146837a; the live default branch was checked at a03e8ce483bdbf3811fa8980137bcbc1f9db3a73 on 30 November 2026. Its Table 1/equation (6.2) documentation correction changes no formula. A pinned checkout is not called current upstream.</p><p><strong>Recover the named publication.</strong> The 19-page published Büthe PDF was recovered separately from the 17-page arXiv version; relevant formulas, Table 1, Lemma 1 and the finite/analytic split agree. The exact witness is then proved with fresh source-associated evidence.</p><p><strong>Recover the computation’s records.</strong> The thesis and 35-member archive expose the actual parameter ranges, batches, recorded errors and missing .zsm roots. They do not supply the original source chain.</p><p><strong>Repair the weakest sufficient inputs.</strong> Source-linked finite states, universal C moments/logarithms and signed analytic bridges replace the false broad θ input on each selected proof path. Retained information is reused for the LP blocks and the Fan prime list.</p><p><strong>Close actual consumers.</strong> Real-cell bounds, least onset/coefficient, concrete prime intervals and actual Φ iteration are compiled; the final source-cold replay and canonical evidence are tracked separately.</p></div>')
    locators = {
        'buthe': ('Theorem 2 (1.5)–(1.7), pp. 1992; Lemma 1 and (6.2), p. 2004; Table 1, p. 2005', buthe_url),
        'lee-nosal': ('Theorem 1.2 (3), p. 2; proof (25), p. 10; Corollary 1.3 (4)–(7), p. 3', ln_url),
        'axler': ('Theorem 1 (1.4), p. 2; proof and (2.3), p. 6', ax_url),
        'lichtman-pomerance': ('Proposition 2.1, p. 6; Section 4.1, Lemma 4.1 and (4.1), pp. 15–16', lp_url),
        'fan-pomerance': ('Sections 4–5, pp. 174–181; equations (19)–(23), pp. 181–183; Theorem 1, p. 171', fp_url),
        'BKLNW': ('Corollary 11.2, equation (3.39), table k=2, M=3.965, X₀=2; p. 16', bk_url)}
    version_prose = {
        'buthe': ('Büthe — An analytic method for bounding ψ(x)', 'The actual 19-page Math. Comp. 87 (2018) publication and the 17-page arXiv v2 were both inspected. The relevant theorem formulas, Lemma 1, equation (6.2), Table 1 and finite/analytic split agree.'),
        'lee-nosal': ('Lee–Nosal — arXiv:2312.05628v4, 2 October 2025', 'The used primary version is the 14-page arXiv v4. Official Elsevier XML confirms the June 2026 journal identity but contains metadata only. Exact UWE institutional repository PDF routes were located; their responses and publisher full-text/PDF routes were unavailable. The actual journal formulas remain un-compared; identity with arXiv is not assumed.'),
        'axler': ('Axler — New estimates for some functions defined over primes', 'The INTEGERS 18 (2018), A52 journal PDF and the recovered Zenodo copy are byte-identical. The used theorem and proof locators are in that publication.'),
        'lichtman-pomerance': ('Lichtman–Pomerance — Explicit estimates for the distribution of numbers free of large prime factors', 'The used primary source is the 19-page author version dated 25 September 2017, linked by Pomerance’s official publication list. Official Elsevier XML confirms the JNT 183 (2018), pp. 1–23 identity but contains metadata only; full-text and PDF retrieval attempts did not yield the published formulas. Their comparison remains unresolved; the author final is not relabelled the journal version.'),
        'fan-pomerance': ('Fan–Pomerance — An inequality related to the sieve of Eratosthenes', 'The actual publisher-formatted 15-page JNT 254 (2024), pp. 169–183, is pinned. The base, large-u branch, weighted-prime formula and five-stage argument were read in this source.'),
        'BKLNW': ('BKLNW — arXiv v2 and published Math. Comp. 90 (2021)', 'The actual 35-page AMS journal PDF was recovered and independently read. Corollary 11.2, equation (3.39), printed p. 2297/PDF p. 17, row k=2, M=3.965, X₀=2 agrees exactly with arXiv v2 p. 16 and the Lean contract: strict absolute error for every real x ≥ 2. This closes the selected-statement version comparison, not the original computational proof; the institutional-licence PDF is retained locally and not redistributed.')}
    add('<div class="stack">')
    for item in six['rows']:
        locator,url = locators[item['family']]
        title,explanation = version_prose[item['family']]
        add('<article class="panel"><h3>'+esc(title)+'</h3><p>'+cite(url,locator,'Exact primary locator')+'</p><p>'+esc(explanation)+'</p><p class="receipt">'+''.join(esc(Path(x['file']).name)+' · SHA-256 <code>'+x['sha256']+'</code><br>' for x in item['source_files'])+'</p></article>')
    add('</div><p><strong>Two journal comparisons remain unresolved:</strong> Lee–Nosal journal-versus-arXiv and Lichtman–Pomerance journal-versus-author. Their used primary claims are recovered, version-pinned and displayed above; publisher/repository fetch failures establish no source absence and no mathematical mismatch. The bounded attempts are recorded in '+receipt('analytic/journal-comparisons-v1/SOURCE_VERSION_ATTEMPTS_SAFE_v1.json','Exact retrieval and unresolved-obligation ledger')+'. BKLNW’s selected journal statement is independently aligned: '+cite('https://www.ams.org/journals/mcom/2021-90-331/S0025-5718-2021-03643-1/S0025-5718-2021-03643-1.pdf#page=17','Corollary 11.2 (3.39), printed p. 2297','Actual AMS publication')+'; '+receipt('finite/bklnw-journal-check-v1/SOURCE_COMPARISON.json','Version comparison')+'; '+receipt('analytic/journal-comparisons-v1/BKLNW_INDEPENDENT_READBACK_v1.json','Independent page/Lean readback')+'. The selected consumer-root ledger is not a full IEANTN source-claim census.</p></section>')

    add('<section id="exposition"><h2>9. Research interpretation</h2><p>This experiment separates three different outcomes: a counterexample to a displayed input, a verified replacement on the domain actually needed, and a complete downstream application of that replacement. They should not be collapsed. An isolated prime gap invalidates the original real onset, while leaving many higher-range uses unrefuted. The least onset moves to 1427. At the old onset, the least uniform coefficient is controlled by a one-sided limit, which explains why a strict bound at every point can still have a least coefficient.</p><p>The computational repair is economical in what it preserves. The preserved 12,000-cutoff replacement C prefix program is not replaced by a second unrelated numerical claim. Its retained words become shared evidence. Count and first-moment summaries allow a full real interval to be transported by log chords and tangents, while the independently verified source programs establish what those summaries and endpoint words mean. Numerical search chooses a candidate grid; it does not certify it. The final mathematical objects are source-linked enclosures and typed implications, rather than successful process exits.</p><p>The downstream results illustrate two forms of reuse. Backward analysis shows that some consumers require only a restricted range or a less demanding left-limit allowance. For the real rough-count iteration, accepting the weaker sufficient θ upper coefficient 2.04 allows the explicit finite-sieve premise to disappear from the final type and proof value. Retaining the cube-root contribution establishes the needed deficit sign from the global ψ band alone. The numerical provider is then composed with a generic epsilon-budget consumer; all five real steps remain proved. This is a formal input reduction, while the remaining literature statements retain their original computational provenance.</p><p>Forward analysis uses retained state richer than a uniform error constant: two prefix words sharpen local weighted observables, and an already-used prime count establishes a prime list’s completeness. The full real rough-count iteration is a stronger test than an algebraic factor comparison, because the actual counting function, prime endpoints and all five domains must connect.</p><p>The study supports a bounded conclusion about IEANTN: explicit interfaces and preserved numerical evidence can make a mathematical repair propagate across selected dependencies, with concrete new consumers and fewer hidden assumptions. It does not demonstrate automatic repair of an entire theorem network, full verification of four papers, or source-first certification of the original 10¹⁹ zero-sum computation. Those limits are mathematical and provenance obligations, not merely a request for a larger memory limit.</p></section>')

    add('<section id="inspection"><h2>10. Inspect exact code and receipts offline</h2><p>Every code link above opens the corresponding full source below at its declaration line. Use <strong>Download exact file</strong> to save the embedded original bytes. Line numbers and SHA-256 identify the written source; this viewer is not itself proof verification. No network, CDN, extension or math-rendering service is needed.</p><div class="source-list">')
    for entry in source_entries:
        name = Path(entry['relative']).name
        encoded = base64.b64encode(entry['data']).decode()
        add('<details class="source" id="'+entry['id']+'"><summary>Open exact source · '+esc(entry['relative'])+'</summary><div class="source-head">'+str(len(entry['lines']))+' lines · '+str(len(entry['data']))+' bytes<br>SHA-256 <code>'+entry['sha256']+'</code><br><a class="download" download="'+esc(name,quote=True)+'" href="data:application/octet-stream;base64,'+encoded+'">Download exact file</a></div><pre aria-label="Numbered source '+esc(name,quote=True)+'">')
        for number, line in enumerate(entry['lines'],1):
            add('<span class="line" id="'+entry['id']+'-L'+str(number)+'"><span class="no" aria-hidden="true">'+str(number)+'</span>'+esc(line)+'</span>')
        add('</pre></details>')
    add('</div><h3>Hash-linked evidence receipts</h3><p class="small">These receipt downloads contain exact execution/provenance evidence. Their success labels retain their original scope; a kernel-only or physical-run receipt is not silently relabeled source-first PV.</p>')
    add('<p class="small">Full JSON receipts are embedded as lossless gzip downloads to keep this one file compact. Each entry shows the original JSON hash and the compressed-download hash. Decompressing restores the exact original bytes; the evidence bundle also contains the raw JSON.</p>')
    for i,obj in enumerate(receipts,1):
        compressed=gzip.compress(obj['data'],mtime=0)
        obj['compressed_sha256']=sha(compressed)
        obj['compressed_bytes']=len(compressed)
        obj['original_bytes']=len(obj['data'])
        obj['download_name']=Path(obj['relative']).parent.name+'-'+Path(obj['relative']).name+'.gz'
        require(gzip.decompress(compressed)==obj['data'],'Lossless receipt compression failed')
        add('<details class="more" id="receipt-'+str(i)+'"><summary>'+esc(obj['label'])+'</summary><div class="inside"><p><code>'+esc(obj['relative'])+'</code></p><p>'+esc(str(obj['status']))+'</p><p class="receipt">Original JSON: '+str(obj['original_bytes'])+' bytes · SHA-256 <code>'+obj['sha256']+'</code><br>Gzip download: '+str(obj['compressed_bytes'])+' bytes · SHA-256 <code>'+obj['compressed_sha256']+'</code></p><a download="'+esc(obj['download_name'],quote=True)+'" href="data:application/gzip;base64,'+base64.b64encode(compressed).decode()+'">Download full receipt (.json.gz)</a></div></details>')
    add('</section><footer><p>Built '+esc(built)+'. Local branch <code>'+esc(branch)+'</code>; observed repository HEAD <code>'+esc(refresh.get('local_commit',head))+'</code>. Mathematical working-tree sources are identified independently by the embedded file hashes. '+esc(refresh.get('commit_status','Draft: final local commit association pending.'))+'</p><p>No publication, push, PR or author contact is performed by this report builder. Original sources, old experimental outcomes and trust boundaries are preserved. The report is one standalone HTML file with static MathML and optional local source-navigation JavaScript.</p><details class="more"><summary>Embedded math font and license</summary><div class="inside"><p>The unmodified STIX Two Math font v2.13b171 is embedded so Greek and mathematical glyphs render offline without a system-font installation. Copyright 2001–2021 The STIX Fonts Project Authors. '+cite('https://github.com/stipub/stixfonts/tree/v2.13b171','pinned release','Font source')+'.</p><pre style="white-space:pre-wrap;font-size:11px">'+esc(font_license)+'</pre></div></details></footer></main><script>'+SCRIPT+'</script></body></html>')
    rendered = '\n'.join(parts)
    require('<script src=' not in rendered and '<link rel="stylesheet"' not in rendered, 'External rendering dependency')
    require(rendered.count('<math ') > 20, 'Expected statically rendered mathematics')
    for record in provenance.values():
        require(sha(record['actual_path'].read_bytes())==record['sha256'],
                'Renderer input changed during the build: '+record['logical_path'])
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(rendered)
    metadata = {'status': 'BUILT_FINAL_LOCAL_REPORT' if final else ('BUILT_DRAFT_REPORT_FINAL_CANONICAL_REFRESH_PENDING' if app else 'BUILT_DRAFT_REPORT_FINAL_REPLAY_PENDING'),
                'html_sha256': sha(args.output.read_bytes()), 'bytes': args.output.stat().st_size,
                'source_files': [{'path':x['relative'],'sha256':x['sha256'],'bytes':len(x['data'])} for x in source_entries],
                'receipts': [{k:v for k,v in x.items() if k!='data'} for x in receipts],
                'builder_sha256':sha(Path(__file__).read_bytes()), 'static_math_blocks':rendered.count('<math '),
                'embedded_math_font_sha256':sha(font),'font_license_sha256':sha((font_root/'OFL.txt').read_bytes()),
                'built_utc':built,'repository_branch':branch,'observed_repository_head':head,
                'refresh_sha256':sha(args.refresh.read_bytes())if args.refresh else None,
                'evidence_read_directly':True, 'final_application_receipt_present':app is not None,
                'one_standalone_HTML':True,'external_rendering_dependencies':False}
    metadata['receipt_compression']='Deterministic lossless gzip; raw and compressed SHA-256 preserved for every receipt'
    args.output.with_suffix('.build.json').write_text(json.dumps(metadata,indent=2)+'\n')
    inventory={'schema':'buthe-repair-report-render-inputs-v1',
               'scope':'Every actual renderer source/evidence/primary/asset input; the complete mathematical compilation closure is separately identified by the final source map and proof receipts.',
               'report_sha256':metadata['html_sha256'],'built_utc':built,
               'inputs':[{k:v for k,v in record.items()if k!='actual_path'}for _,record in sorted(provenance.items())],
               'source_viewer_file_count':len(source_entries),'unique_embedded_receipts':len(receipts),
               'mathematical_premises_created_by_renderer':0,
               'private_context_or_transcripts_included':False}
    args.output.with_suffix('.inputs.json').write_text(json.dumps(inventory,indent=2)+'\n')
    print(json.dumps({k:v for k,v in metadata.items() if k in {'status','html_sha256','bytes','static_math_blocks','final_application_receipt_present'}}))


if __name__=='__main__':
    main()
