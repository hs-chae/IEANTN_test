#!/bin/bash
# In a NEW workspace constructed by setup.py. No model dispatch.
set -eu -o pipefail
mkdir compute/work/test
cp tools/c.cu compute/work/test/
cp -r corpus/common compute/papers/adv
bash tools/device.sh >records/dev
python3 -B tools/common.py
python3 -B tools/adversarial.py
python3 -B tools/runtime.py fixture probe
python3 -B tools/exercise.py >records/service-recheck
