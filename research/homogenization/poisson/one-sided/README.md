# Poisson homogenization with several one-sided sources

**Theorem (computer-assisted).** Let n >= 3 and suppose at least two sources are one-sided (exactly one rate is zero). Suppose also that every other changing source has both rates >= 900, or has |log(lambda/mu)| <= s/21, where s^2 = sum (sqrt(lambda) - sqrt(mu))^2 over the remaining sources. Then D > 0.908 H. If only one-sided sources change, then H <= D.

Combined with the one-exception note, any counterexample to D >= c_2 H with n >= 3 must contain a changing source with both rates positive and one of them below 1681. The unrestricted conjecture remains open. The proof uses Theorem 4 (Gaussian replacement) of the one-exception note.

The paper also shows that the labelled distance H_lab cannot prove the conjecture: the list (0,t), (t,0), (r,r) has D/H_lab -> 9/14.

## Files

- `poisson-one-sided.tex`, `.pdf`: the note.
- `verify_arb.cpp` and `rigor.h`: the certificate for Proposition 3. Every acceptance test is decided in Arb ball arithmetic. Binary64 only proposes cells, slopes and tangent points.
- `verify_arb.log`: the replay log.
- `constants.py`: ball-arithmetic checks of every other numerical constant.
- `verify.cpp`: the original binary64 search, kept for comparison. It is not part of the proof.
- `check.py`: independent floating-point spot checks. It is not part of the proof.

## Reproduce

    sudo apt-get install libflint-dev     # FLINT 3
    pip install python-flint
    g++ -O2 -std=c++17 -fno-fast-math -o verify_arb verify_arb.cpp -lflint -lgmp -lmpfr
    for m in 3 2; do ./verify_arb $m 0 2 & ./verify_arb $m 1 2 & wait; done   # about 2 minutes on 2 cores
    python3 constants.py

All four runs must print PASS, with 90,311 cells for z >= 3 and 4,702 for z = 2.
