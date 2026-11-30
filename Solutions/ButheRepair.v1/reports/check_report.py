#!/usr/bin/env python3
"""Measure the actual offline report in Chromium at desktop and phone widths."""
import argparse
import gzip
import hashlib
import importlib.metadata
import json
from pathlib import Path
from playwright.sync_api import sync_playwright


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda:stream.read(1024*1024),b''):
            h.update(block)
    return h.hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--report',type=Path,required=True)
    p.add_argument('--repository',type=Path,required=True)
    p.add_argument('--evidence-root',type=Path,required=True)
    p.add_argument('--work',type=Path,required=True)
    args=p.parse_args()
    require(not args.work.exists(),'Fresh report-QA output directory required')
    args.work.mkdir(parents=True)
    metadata=json.loads(args.report.with_suffix('.build.json').read_text())
    require(digest(args.report)==metadata['html_sha256'],'Report and build receipt differ')
    measured=[]
    errors=[]
    screenshots=[]
    downloads=[]
    with sync_playwright() as pw:
        browser=pw.chromium.launch(headless=True)
        browser_version=browser.version
        executable=Path(pw.chromium.executable_path)
        for name,width,height in [('desktop',1280,900),('phone',375,812)]:
            context=browser.new_context(viewport={'width':width,'height':height},offline=True,
                                        accept_downloads=True,reduced_motion='reduce')
            page=context.new_page()
            requests=[]
            page.on('request',lambda request:requests.append(request.url))
            page.on('pageerror',lambda error:errors.append(str(error)))
            page.goto(args.report.resolve().as_uri(),wait_until='load')
            page.evaluate('document.fonts.ready')
            require(page.evaluate('document.fonts.check(\'16px "ReportMath"\',"θψεΦ∑∫√")'),
                    'Embedded mathematical font did not load')
            page.wait_for_timeout(150)
            measurements=page.evaluate('''() => ({
                width:innerWidth, documentWidth:document.documentElement.scrollWidth,
                bodyWidth:document.body.scrollWidth,
                mathCount:document.querySelectorAll('math').length,
                renderedMath:[...document.querySelectorAll('math')].filter(x=>x.getBoundingClientRect().width>0&&x.getBoundingClientRect().height>0).length,
                localMathScroll:[...document.querySelectorAll('.formula')].filter(x=>x.scrollWidth>x.clientWidth+1).length,
                brokenAnchors:[...document.querySelectorAll('a[href^="#"]')].map(a=>a.getAttribute('href').slice(1)).filter(id=>id&&!document.getElementById(id))
            })''')
            require(measurements['documentWidth']<=width+1,'Page horizontal overflow at '+name)
            require(measurements['mathCount']>=20 and measurements['renderedMath']==measurements['mathCount'],
                    'MathML did not render')
            require(not measurements['brokenAnchors'],'Broken source/section links')
            for section in ['top','consumers','inspection']:
                if section=='top':page.evaluate('scrollTo(0,0)')
                else:page.locator('#'+section).scroll_into_view_if_needed()
                page.wait_for_timeout(200)
                target=args.work/(name+'-'+section+'.png')
                page.screenshot(path=str(target))
                screenshots.append({'file':str(target),'sha256':digest(target)})
            source_link=page.locator('a[href^="#source-"]').first
            source_link.click()
            page.wait_for_timeout(250)
            require(page.evaluate('''() => {let x=document.getElementById(location.hash.slice(1));return !!x&&!!x.closest('details')&&x.closest('details').open}'''),
                    'Source link did not open the source viewer')
            require(page.evaluate('document.documentElement.scrollWidth')<=width+1,'Source viewer widened page')
            summary=page.locator('details.source[open] summary').first
            summary.focus();summary.press('Enter')
            require(page.locator('details.source[open]').count()==0,'Keyboard did not close source viewer')
            if name=='desktop':
                for filename in ['buthe_theta_cells.c','prime_block_moment.c','endpoint_log_lower.c','ThetaFinite.lean','FanExactBudget.lean']:
                    link=page.locator('a[download="'+filename+'"]')
                    require(link.count()==1,'Ambiguous embedded download '+filename)
                    link.locator('xpath=ancestor::details').evaluate('(x)=>x.open=true')
                    with page.expect_download() as info:link.click()
                    download=info.value
                    target=args.work/filename
                    download.save_as(str(target))
                    candidates=[r for r in metadata['source_files']if Path(r['path']).name==filename]
                    require(len(candidates)==1,'Ambiguous source manifest '+filename)
                    expected=candidates[0]
                    require(digest(target)==expected['sha256']==digest(args.repository/expected['path']),
                            'Downloaded bytes differ '+filename)
                    downloads.append({'file':filename,'sha256':digest(target),'bytes':target.stat().st_size})
                compressed=max(metadata['receipts'],key=lambda x:x['original_bytes'])
                link=page.locator('a[download="'+compressed['download_name']+'"]')
                require(link.count()==1,'Compressed receipt download is absent or ambiguous')
                link.locator('xpath=ancestor::details').evaluate('(x)=>x.open=true')
                with page.expect_download()as info:link.click()
                target=args.work/compressed['download_name']
                info.value.save_as(str(target))
                restored=gzip.decompress(target.read_bytes())
                original=(args.evidence_root/compressed['relative']).read_bytes()
                require(digest(target)==compressed['compressed_sha256']and restored==original
                        and hashlib.sha256(restored).hexdigest()==compressed['sha256'],
                        'Downloaded gzip does not restore exact original receipt bytes')
                downloads.append({'file':compressed['download_name'],'sha256':digest(target),
                                  'decompressed_sha256':hashlib.sha256(restored).hexdigest(),
                                  'decompressed_bytes_match_original':True,'bytes':target.stat().st_size})
            external=[u for u in requests if u.startswith(('http://','https://'))]
            require(not external,'Offline page attempted external resource requests')
            measurements['name']=name;measurements['external_requests']=external
            measured.append(measurements)
            context.close()
        browser.close()
    require(not errors,'Browser JavaScript error')
    receipt={'status':'PASS_ACTUAL_OFFLINE_DESKTOP_PHONE_MATHML_SOURCE_NAVIGATION_DOWNLOADS',
             'report_sha256':digest(args.report),'report_bytes':args.report.stat().st_size,
             'QA_source_sha256':digest(Path(__file__)),'playwright_version':importlib.metadata.version('playwright'),
             'browser_version':browser_version,'browser_executable_sha256':digest(executable),
             'measurements':measured,'downloads':downloads,'screenshots':screenshots,'javascript_errors':errors,
             'exact_source_download_controls':5,'gzip_receipt_browser_download_controls':1,
             'gzip_browser_download_restores_exact_original_JSON':True}
    (args.work/'RESULT.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({'status':receipt['status'],'measurements':measured,'downloads':len(downloads)}))


if __name__=='__main__':main()
