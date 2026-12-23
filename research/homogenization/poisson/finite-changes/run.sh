#!/bin/bash
set -eu
mkdir -p output
python3 constants.py
flags=()
if [[ ${1:-} == replay ]]; then flags+=(-DREPLAY); fi
g++ "${flags[@]}" -std=c++17 -O3 -fopenmp -fsanitize=undefined -fno-sanitize-recover=all certificate.cpp -o output/cert
output/cert 6553 9000 480 400 240 >output/early
output/cert 9000 288359 200 160 120 >output/late
for part in early late; do
    python3 propose.py "output/$part" >"output/$part.log"
    python3 verify.py "output/$part"
done
g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all audit_vertices.cpp -o output/audit_vertices
output/audit_vertices output/early output/early.phi 131
output/audit_vertices output/late output/late.phi 558
