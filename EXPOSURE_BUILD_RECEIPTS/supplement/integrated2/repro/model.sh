#!/bin/bash
set -eu
mkdir -p control/model
cp repro/revision.json control/model/
cd control/model
url=https://huggingface.co/Xenova/all-MiniLM-L6-v2/resolve/751bff37182d3f1213fa05d7196b954e230abad9
for p in tokenizer.json onnx/model_quantized.onnx;do
 curl -fsSL --retry 2 --max-time 100 "$url/$p" -o "${p##*/}"
done
sha256sum tokenizer.json model_quantized.onnx
python3 -IB -OO - <<'PY'
from pathlib import Path
import json,hashlib
for p,h in json.loads(Path('../../freeze.json' if Path('../../freeze.json').exists()else '../../public/freeze.json').read_bytes())['files'].items():
 if p.startswith('control/model/') and hashlib.sha256(Path(Path(p).name).read_bytes()).hexdigest()!=h:raise ValueError(p)
PY
