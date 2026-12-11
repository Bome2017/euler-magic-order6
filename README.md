# A proper Euler magic matrix of order 6

[Public archival release v1.0.0](https://github.com/Bome2017/euler-magic-order6/releases/tag/v1.0.0) · 2026-12-11 (UTC) · [File checksums](SHA256SUMS)

Sanjit Singh Mehat · Independent Researcher

[Editorial revision, 11 December 2026](manuscript/order6_euler_magic.pdf) · [LaTeX source](manuscript/order6_euler_magic.tex) · [Published arXiv v1](https://arxiv.org/abs/2608.15318v1)

This edition contains the revised manuscript and its verification materials. The arXiv link identifies the original preprint.

With TeX Live, pdfLaTeX and latexmk installed, build the article in a working copy.

```sh
(cd manuscript && latexmk -pdf -interaction=nonstopmode -halt-on-error order6_euler_magic.tex)
```

See [provenance](PROVENANCE.md), [rights and attribution](RIGHTS.md), [AI use](AI_USE.md) and [citation metadata](CITATION.cff).

## Exact checks

Run from the package root using Python 3.9 or later. Only the standard library is needed.

```sh
python3 -B supplementary/compare_manuscript.py
python3 -B supplementary/ORDER6_MINIMAL_VERIFIER.py
python3 -B supplementary/independent_validation_claude.py
python3 -B supplementary/crosscheck_and_controls.py formal/RequestProject/EulerMagic6.lean
```

The first command compares the two printed arrays with the data and checker. The others check the Gram identities, both diagonal sums, distinct absolute values, determinants, Lean transcriptions, known examples and deliberate errors. The witnesses in manuscript order have constants 18500 and 43290.

## Lean

Install Git and elan, with network access to obtain the locked Lean and Mathlib dependencies. Run from the package root in a fresh copy. Keep the supplied manifest and toolchain file unchanged.

```sh
cd formal
lake exe cache get
lake build +RequestProject.EulerMagic6
lake env lean Axioms.lean
```

Lean 4.28.0 and Mathlib revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365` are pinned. The six reports should name only `propext`, `Classical.choice` and `Quot.sound`. The existential proof uses `M6` at 43290. The displayed first witness is `M6b` at 18500. The last report covers the lower bound 2485.
