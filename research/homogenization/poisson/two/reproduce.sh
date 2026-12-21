#!/bin/bash
set -euo pipefail
python3 audit_exact.py
python3 high_cert.py
python3 one.py
python3 ratio_cert.py
(cd boundary && sh run.sh original)
flags=(-std=c++17 -O3 -ffp-contract=off -fno-fast-math)
g++ "${flags[@]}" special.cpp -o special
./special
g++ "${flags[@]}" medium.cpp -o medium
./medium | tee medium.new
diff -u medium.log medium.new
g++ "${flags[@]}" -march=native -fopenmp-simd finite.cpp -o finite
pids=()
for i in 0 2 4 6 8;do
 ./finite "$i" "$((i+2))" >"part$i" &
 pids+=("$!")
done
for p in "${pids[@]}";do wait "$p";done
cat part0 part2 part4 part6 part8 >finite.new
diff -u finite.log finite.new
echo 'All certificates reproduced.'
