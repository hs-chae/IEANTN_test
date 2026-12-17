set -eu
date -u
python3 -V
python3 -m pip freeze 2>/dev/null |grep -Ei '^(pymupdf|onnxruntime|tokenizers|numpy|packaging|flatbuffers|typing.extensions)==' || python3 -c 'import importlib.metadata as m;print({k:m.version(k) for k in "pymupdf onnxruntime tokenizers numpy packaging flatbuffers typing_extensions".split()})'
codex --version
tools/bwrap --version
compute/generic/lean/bin/lean --version
g++ --version
nvcc --version
/usr/bin/python3 -c 'import numpy,scipy,mpmath,sympy,sys; print(sys.version,numpy.__version__,scipy.__version__,mpmath.__version__,sympy.__version__)'
sha256sum /etc/nvcc.profile /usr/bin/{python3,bash,g++,gcc,nvcc} /usr/lib/nvidia-cuda-toolkit/bin/nvcc
