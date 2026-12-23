# Poisson homogenization at high rates

**Theorem (computer-assisted).** Let R >= 5/2 and suppose sqrt(lambda_i mu_i) >= R for every source with lambda_i != mu_i. Then H <= H_lab <= (1 + 0.26/R) D, for every number of sources. In particular D > c_2 H when R >= 2.56.

The unrestricted conjecture D >= c_2 H remains open. It is reduced to lists with a changing source of sqrt(lambda mu) < 2.56.

- `poisson-high-rate.tex`, `.pdf`: the note.
- `certify.cpp`, `rigor.h`, `certify.log`: the certificate for inequality (I), decided in Arb ball arithmetic.
- `check.py`: independent enumeration of D, Psi and H_lab on Poisson lists. It is not part of the proof.

      sudo apt-get install libflint-dev     # FLINT 3
      g++ -O2 -std=c++17 -fno-fast-math -ffp-contract=off -o certify certify.cpp -lflint -lgmp
      ./certify                             # about 90 seconds, must end with ALL PASS
      python3 check.py                      # needs numpy and scipy
