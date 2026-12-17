#!/bin/bash
set -eu
cd control/model
url=https://huggingface.co/Xenova/all-MiniLM-L6-v2/resolve/751bff37182d3f1213fa05d7196b954e230abad9
for p in tokenizer.json onnx/model_quantized.onnx;do
 curl -fsSL --retry 2 --max-time 100 "$url/$p" -o "${p##*/}"
done
sha256sum tokenizer.json model_quantized.onnx
