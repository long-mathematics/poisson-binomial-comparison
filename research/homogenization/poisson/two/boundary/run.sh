#!/bin/sh
set -eu
python3 check-counts.py
python3 local.py
python3 direct.py
python3 boundary.py
python3 interior.py
python3 mixed.py
if [ "$#" -gt 0 ]; then
 g++ -O3 -std=c++17 -fno-fast-math -ffp-contract=off poisson.cpp -o poisson
 ./poisson
fi
