#!/bin/bash
set -eu
ulimit -s 32768
program=${1:-cones}
g++ -O3 -std=c++17 -ffp-contract=off -fno-fast-math "$program.cpp" -o "$program"
mkdir -p logs
pids=()
for spec in '80 512 16 88' '44 256 8 64' '32 128 4 48' '49 128 4 76' '77 128 4 128';do
    "./$program" $spec > "logs/$program-${spec%% *}.log" &
    pids+=($!)
done
for id in "${pids[@]}";do wait "$id"; done
tail -n1 logs/"$program"-*.log
