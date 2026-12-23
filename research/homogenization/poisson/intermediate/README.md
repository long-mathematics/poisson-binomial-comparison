# Intermediate rates in Poisson homogenization

The research note contains the mathematical argument and error budgets. These files test inequalities over the full stated parameter regions. Only examples.py performs an illustrative numerical calculation.

## Primary verification

Use Python 3.10 or later with assertions enabled and GNU C++17. Use the default IEEE round-to-nearest environment, binary64 doubles, gradual underflow and no fast math. The large chart allocates several megabytes of stack across recursive calls. The commands below set a 64 MiB stack limit for this shell.

```sh
set -eu
ulimit -s 65536
python3 check_fourier.py
g++ -std=c++17 -O3 -fno-fast-math -ffp-contract=off pool.cpp -o pool
g++ -std=c++17 -O3 -fno-fast-math -ffp-contract=off triple.cpp -o triple
./pool > small.log
./triple > large.log
tail -n 1 small.log large.log
```

The rational calculation should print upper bounds 46458, 42610 and 60109, 56021 in millionths. The small and large programs should reach orientation 0 at 6.25 and 41.000. The large program takes optional start and exclusive stop indices in units of 1/8. The archived run partitions the indices into [20,97), [97,174), [174,251), [251,328). Each partition resets its counters. The unpartitioned run covers those same boxes. A nonzero status or the word fail means the certificate did not complete.

## Alternate arithmetic

The replays retain the subdivision and logical tests. They change how the Poisson probabilities are constructed. Use an x86-64 platform with extended-precision long double for replay_large.cpp. It uses forward recurrence from zero even for means above 5500.

```sh
g++ -std=c++17 -O3 -ffp-contract=off -fsanitize=undefined -fno-sanitize-recover=all replay.cpp -o replay
g++ -std=c++17 -O3 -ffp-contract=off replay_large.cpp -o replay_large
./replay 0 25 > small-replay.log
./replay_large > large-replay.log
tail -n 1 small-replay.log large-replay.log
```

The small replay takes two required indices in units of 1/4. The archived small replay partitions [0,25) into five pieces. Expected total counts are in Section 4. Threshold proposals and resulting test counts may vary across builds. Successful coverage is the acceptance condition. The replays are checks against arithmetic implementation errors. They do not supply independent proofs of the interpolation bounds.

## Illustration and typesetting

Run python3 examples.py for the derivative illustrations. The output has no certified tail or rounding bounds. Compile the TeX file twice with a current LaTeX installation or use Tectonic.
