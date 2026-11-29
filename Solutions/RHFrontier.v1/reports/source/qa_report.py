from pathlib import Path
import json,hashlib,time,argparse,os,tempfile
from playwright.sync_api import sync_playwright
B=Path(__file__).resolve().parent
ap=argparse.ArgumentParser(allow_abbrev=False);ap.add_argument('--work',type=Path,required=True);a=ap.parse_args();W=a.work.resolve();W.mkdir(parents=True,exist_ok=True);os.environ['TMPDIR']=str(W);tempfile.tempdir=str(W)
f=B/'IEANTN_RH_FRONTIER_REPORT.html';before=hashlib.sha256(f.read_bytes()).hexdigest();rows=[];render=json.loads((B/'RENDER_RECEIPT.json').read_text());expected_math=render['MathML_blocks'];expected_rows=render['inventory_rows'];source_commit=json.loads((B/'report_data.json').read_text())['publication']['release_commit']
def need(v,s):
 if not v:raise ValueError(s)
with sync_playwright() as p:
 browser=p.chromium.launch(headless=True)
 for name,viewport in [('desktop',{'width':1440,'height':1050}),('mobile',{'width':390,'height':844})]:
  context=browser.new_context(viewport=viewport,device_scale_factor=1)
  requests=[];errors=[]
  context.route('http://**/*',lambda route:route.abort())
  context.route('https://**/*',lambda route:route.abort())
  page=context.new_page();page.on('request',lambda r:requests.append(r.url));page.on('pageerror',lambda e:errors.append(str(e)))
  page.goto(f.as_uri(),wait_until='load');page.evaluate('document.fonts.ready')
  need(page.title().startswith('IEANTN RH frontier'),'Wrong actual report')
  need(page.locator('math').count()==expected_math,'All static MathML blocks required')
  need(page.locator('#inventory-table tbody tr').count()==expected_rows,'Exact frozen inventory count')
  need(page.locator('.source-card').count()==4,'Exact source finding card count')
  need('final scoped research report' in page.locator('.eyebrow').inner_text().casefold(),'Final report header missing')
  code_links=page.locator('a[href*="github.com/hs-chae/IEANTN_test/blob/"]').evaluate_all('(xs)=>xs.map(x=>x.href)')
  need(code_links and all('/'+source_commit+'/' in u for u in code_links),'Current-source links must pin actualCP5')
  with page.expect_download() as download_info:
   page.locator('#paper-independent-reader a[download]').click()
  saved=W/(name+'-scientific-reader.json');download_info.value.save_as(str(saved))
  need(hashlib.sha256(saved.read_bytes()).hexdigest()=='b2a0a0cc3b2413c69aa96f516495fd6c9bd25802c34509ccf2cd1e789807572f','Offline exact reader-receipt download differs')
  need(page.evaluate('document.documentElement.scrollWidth<=window.innerWidth'),'Whole-page horizontal overflow')
  page.evaluate('window.scrollTo(0,0)');page.wait_for_timeout(100)
  page.screenshot(path=str(W/(name+'-top.png')),full_page=False)
  page.locator('.source-card').first.scroll_into_view_if_needed();page.locator('.source-card').first.screenshot(path=str(W/(name+'-source-card.png')))
  page.locator('a[href="#korean"]').click();page.wait_for_timeout(150)
  need(page.locator('#korean').is_visible(),'Korean section missing')
  page.locator('#korean h3').first.scroll_into_view_if_needed();page.screenshot(path=str(W/(name+'-korean.png')),full_page=False)
  search=page.locator('#inventory-search');search.fill('Buthe.v1');count=page.locator('#inventory-count').inner_text();need(count!='0 matching rows','Real node search failed')
  search.fill('no-such-theorem-xyzzzz');need(page.locator('#inventory-count').inner_text().startswith('0 matching rows'),'Empty-result feedback missing')
  search.fill('');need(page.locator('#inventory-count').inner_text().startswith(str(expected_rows)+' matching rows'),'Search recovery failed')
  page.locator('body').click(position={'x':4,'y':4});page.keyboard.press('Home');page.keyboard.press('Tab');focus=page.evaluate('document.activeElement.tagName');need(focus in ['A','BUTTON','SUMMARY','INPUT'],'Keyboard focus absent')
  need(not errors,'Browser errors: '+repr(errors))
  external=[u for u in requests if u.startswith('http://') or u.startswith('https://')];need(not external,'Report fetched external runtime asset')
  rows.append({'viewport':name,'size':viewport,'MathML_blocks':expected_math,'inventory_rows':expected_rows,'source_cards':4,'external_requests':external,'page_errors':errors,'whole_page_horizontal_overflow':False,'keyboard_focus_tag':focus,'search_filter_and_empty_recovery':True,'CP5_code_links_checked':len(code_links),'inline_scientific_reader_download_sha256':'b2a0a0cc3b2413c69aa96f516495fd6c9bd25802c34509ccf2cd1e789807572f'})
  context.close()
 browser.close()
need(hashlib.sha256(f.read_bytes()).hexdigest()==before,'Report changed during browser QA')
result={'status':'PASS_FINAL_OFFLINE_DESKTOP_MOBILE_KEYBOARD_SEARCH_STATIC_MATH_QA','html_sha256':before,'rows':rows,'note':'SHA-bound final report UI QA. Source/proof and evidence-delivery acceptance are separate. Screenshots require human visual inspection.'}
(W/'BROWSER_QA.json').write_text(json.dumps(result,indent=2)+'\n');print(result['status'])
