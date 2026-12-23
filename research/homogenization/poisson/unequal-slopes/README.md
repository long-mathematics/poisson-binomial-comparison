# Unequal likelihood slopes in three-source Poisson homogenization

[Research note](unequal-slopes.pdf) · [LaTeX](unequal-slopes.tex)

Leave one of the three experiments unrestricted. For each other pair write $x_i=(\lambda_i+\mu_i)/2$ and put $s^2=\sum_i(\lambda_i-\mu_i)^2/x_i$. The computer-assisted result is $D\ge .908H_{\rm lab}$ if both midpoints lie in $[5,32]$ and $s\le .10$. The cutoff is $.20$ when the third pair is one-sided or its distance $d$ satisfies $d\le s/10$ or $d\ge 5s/2$. Both ordinary directions are free. This does not cover arbitrary triples.

The [finite-change extension](../finite-changes/) removes the cutoff on $s$ throughout the same midpoint square and uses this note for the small-change range.

## Reproduction

Run from this directory with Python 3.10 or later, Bash and GNU C++17. Keep assertions enabled. The primary programs assume IEEE binary64 round to nearest, gradual underflow, correctly rounded square root and no fast math. The replay uses extended-precision long double on x86-64.

```sh
set -eu
python3 audit.py
python3 scalar.py
g++ -O3 -std=c++17 -ffp-contract=off boundB.cpp -o boundB
./boundB
bash run.sh cones
g++ -O3 -std=c++17 -ffp-contract=off replay_B.cpp -o replay_B
./replay_B
bash run.sh replay_cones
```

The shell script runs five disjoint ranges of smaller-rate indices concurrently. Each command takes a start, maximum second index, denominator and inclusive last first index. The other rate ranges from the first index to the maximum. The first two ranges overlap the next mesh at an endpoint. A nonzero exit or a missing final row invalidates a run.

| Mesh denominator | First indices | Last second index |
| --- | --- | --- |
| 16 | 80 through 88 | 512 |
| 8 | 44 through 64 | 256 |
| 4 | 32 through 48, 49 through 76, 77 through 128 | 128 |

## Audit record

The primary computation visited 12,945,128 triangles. The alternate arithmetic replay visited 12,997,964. The replay changes the probability recurrence, the conditional moment calculation, the order of summation, the tie choice, the proposed supporting event, the truncation and the acceptance allowance. It uses the same geometric covering argument. The two programs for the one-count bound use different meshes. Section 5 details rounding and truncation. The [record](audit-log.txt) includes the last row of each range, the knot bounds and the rational checks.

The fixed-threshold interpolation and the signed extension across zero apply to the tangent responses. Section 3 supplies the separate finite-change proof. In particular the even Taylor remainder uses the absolute score mean $2d$. This factor is included in the corrected certificate and in the rational audit.
