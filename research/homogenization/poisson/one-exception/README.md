# Poisson homogenization with one unrestricted source

This research note proves comparisons for every length from three on, with the hypotheses stated in Theorems 1 and 5. The unrestricted Poisson conjecture remains open.

## Reproducing the bounds

Use a fresh copy of this directory on a system with Python 3.10 or later and GNU g++ supporting C++17, signed 128-bit integers and UBSan. No Python dependencies outside the standard library are required. Keep assertions enabled throughout. Seven parallel jobs are used by default. Changing the thread count in the two launchers does not affect the ordered log.

    python3 run.py
    python3 fourier.py
    python3 audit.py

The first command rebuilds the normal table and jobs from tables.py. It compiles interval.cpp at -O3 and overwrites cert.log. The normal table and executables are generated locally. The second command prints the bounds recorded in fourier.log. It also checks the length ranges, final score margins and word-dependent thresholds using cert.log. The third command requires the normal table generated in the first step. It recompiles at -O2 with undefined-behavior sanitization, overwrites audit.log and compares it byte for byte with cert.log. The two executions share the same mathematical implementation.

Each row in cert.log and audit.log contains the first and last lengths, the two vertex counts and the two integer lower bounds at scale 2^44. Zero in the second field denotes an unbounded length range. See Sections 4 and 6 of the note for the interpolation costs and arithmetic. The raw integer inequalities decide success. Printed floating-point values are for convenience.

## Document

Run pdflatex twice on poisson-one-exception.tex. The PDF is included for reading. All computations in the note can be replayed using only this package. The previous two-source constant is supplied as a benchmark, and the package does not reverify that earlier theorem.
