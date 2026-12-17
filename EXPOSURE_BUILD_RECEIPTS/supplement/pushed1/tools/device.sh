set -eu
for a in NL full; do
 v=()
 if [ "$a" = full ];then v=(--network-input "$PWD/compute/network/full");fi
 /usr/bin/python3 -I tools/isolated_compute.py --work "$PWD/compute/work/test" "${v[@]}" -- /bin/bash --noprofile --norc -c '#gpu
 set -e
 ls /dev
 nvcc -arch=sm_90 c.cu -o c; ./c
 python3 -c "import numpy,scipy,mpmath,sympy; print(numpy.__version__)"
 '
done
