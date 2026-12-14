# A counterexample to the one-sided divisor diversity conjecture

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25191048.svg)](https://doi.org/10.5281/zenodo.25191048)

**Guo Yirui** · Shandong Technology and Business University · 14 December 2026 · [ORCID 0009-0006-6142-7827](https://orcid.org/0009-0006-6142-7827)

[English preprint](Guo-EN.pdf) · [中文论文](Guo-ZH.pdf) · [Archived version](https://zenodo.org/records/25191048)

For a fixed positive integer n, form a chain of factorizations dⱼ eⱼ = jn
starting from d₀ = e₀ = 0. At each step d must increase by at least 2,
and e by at least k. The maximum chain length for k = 1 is
[A400007](https://oeis.org/A400007), and for k = 2 it is
[A400943](https://oeis.org/A400943).

At **n = 126936978565 = 5 × 97 × 197 × 443 × 2999**, these lengths are
**8 and 3**. Thus 8 > 2 × 3 + 1, contradicting the proposed bound for composite n.

## Reproduce the result

Run these commands independently from this directory.

~~~sh
lean Pohl.lean
python verify.py
~~~

* [Pohl.lean](Pohl.lean) uses Lean 4.19.0 with Init only. The file
  checks the concrete counterexample and the negation of the conjecture.
  Compare the axiom reports with [lean-check.txt](lean-check.txt).
* [verify.py](verify.py) uses Python 3.10+ and its standard library.
  It generates ordered factor pairs by trial division and extends all
  valid paths. No paths survive step 9 for k = 1 or step 4 for k = 2.
  Compare with [python-check.txt](python-check.txt).

## Citation and disclosure

Guo, Y. (2026). *A counterexample to the one-sided divisor diversity conjecture*.
Zenodo. [doi:10.5281/zenodo.25191048](https://doi.org/10.5281/zenodo.25191048).

This is an AI-assisted preprint. Codex generated the search, proof, code
and draft as described in the paper. No claim of peer review, priority or
minimality is made. The archived material is available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
