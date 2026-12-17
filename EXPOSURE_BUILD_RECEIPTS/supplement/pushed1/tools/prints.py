from pathlib import Path
import re,sys,json,html
sys.path.insert(0,str(Path(__file__).parent/'scholar'))
from filtering import shingles
d=Path('publication/EXPOSURE_BUILD_RECEIPTS/supplement')
s=set()
for f in [d/'astra63-four/REPORT.html',d/'astra63-demo/REPORT.html',Path('publication/EXPOSURE_BASELINE_STATUS.md'),*Path('compute/network/full/Solutions').glob('Lcm.v*/**/*.lean'),*Path('compute/network/full/Solutions').glob('DudekPlatt.v*/**/*.lean')]:
 s.update(shingles(html.unescape(re.sub('<[^>]*>',' ',f.read_text()))))
for row in json.loads((d/'astra63-four/study/claims.json').read_text()):s.update(shingles(row['claim']['statement']))
for f in Path('corpus/common').glob('*.txt'):s.difference_update(shingles(f.read_text()))
print(len(s))
Path('tools/scholar/prints').write_text('\n'.join(sorted(s))+'\n')
