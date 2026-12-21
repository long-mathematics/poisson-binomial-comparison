# The two-source Poisson constant

Read poisson-two-revised.pdf first. Its revised Section 5 and finite.cpp supersede the earlier interpolation allowance. The exact-value and pooling reports are supporting documents from the preceding stages. Their open-problem statements describe the state at that earlier stage. The all-length sharp constant remains open.

## Verification

Use Linux x86-64 with IEEE binary64, extended precision long double and nearest rounding. The runs used GCC 14.2 and Python 3.12 with assertions enabled. No Python libraries outside the standard library are needed. Run in a fresh extracted directory.

    bash reproduce.sh

The script launches five CPU jobs in parallel for the final subdivision. Allow several minutes. Counters are cumulative within each two-interval job. Each line lists the integer left endpoint of the x interval, the left endpoint of the t interval, and the running count. The sum of the five final counts is 79,359,624. The comparison of transcripts checks reproducibility on the same platform. A valid run on another platform may produce slightly different partitions, which should be investigated separately.

## Dependencies

- Section 1 uses ratio_cert.py and one.py.
- Section 3 uses medium.cpp and Section 4 uses high_cert.py.
- Section 5 uses finite.cpp. Section 6 uses special.cpp, which includes the vector routines from deriv.cpp. The standalone driver in deriv.cpp is unnecessary.
- Section 8 uses audit_exact.py and the sign and curvature checks in boundary/direct.py.
- The boundary folder contains the earlier floating-point proof and independent fixed-point checks. Its script also reproduces other results of the companion report that the present theorem does not require.

Compile each TeX source with pdfLaTeX. The archive contains no executables. The proofs rely on stated arithmetic bounds. They have not undergone formal verification or external peer review.
