# Unbounded Backup Identities and Logarithmic Inspection Menus in Multi-Selection Pandora Search

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24963619.svg)](https://doi.org/10.5281/zenodo.24963619)

Accompanying manuscript, exact rational verification suite, and Lean 4 formalization for multi-selection Pandora's box with nonobligatory inspection, building on Beyhaghi, Han, and Luqman (`arXiv:2612.07825v1`), Beyhaghi and Cai (STOC 2023), and Fu, Li, and Liu (SODA 2023).

## Repository Contents

- [`paper/main.tex`](paper/main.tex), [`paper/references.bib`](paper/references.bib), [`paper/main.pdf`](paper/main.pdf) — Publication manuscript (15 pages, compiled cleanly with `pdflatex` + `bibtex`).
- [`scripts/verify.py`](scripts/verify.py), [`scripts/results.txt`](scripts/results.txt) — Standard-library exact `Fraction` verifier reproducing BHL26 cross-checks, the four-box signal-law LP/minimax DP (`509633437 / 513515137`), sharp budget checks, `O_1`/`committing` examples, the `n = 9` fixed-sample witness, and `m ∈ {1, 3, 4, 6}` checks of the unbounded family.
- [`lean/EndToEnd.lean`](lean/EndToEnd.lean), [`lean/end_to_end_verification.log`](lean/end_to_end_verification.log), [`lean/END_TO_END_AUDIT.md`](lean/END_TO_END_AUDIT.md) — Lean 4.36.0 + Mathlib formalization (`8,032` lines, `130` `#print axioms`-audited public theorems) proving the model, Bellman characterizations, sharp `r/h` budget and predesignated-reserve constants, `0` fixed-sample infimum, `[1 - 2e^{-2}, 30/31]` (`O_1`) and `[1 - 2e^{-2}, 8/9]` (`Committing`) bounds, with explicit audit boundaries documented in [`lean/END_TO_END_AUDIT.md`](lean/END_TO_END_AUDIT.md).

## Reproducing Checks

### 1. Exact Python Rational Verifier

```bash
OPENBLAS_NUM_THREADS=1 python3 -B scripts/verify.py | diff -u scripts/results.txt -
```

Expected exit code: `0` (empty diff).

### 2. Lean 4 End-to-End Formalization

Requires Lean 4.36.0 and a matching Mathlib build environment (`formal-papers` or compatible `lake env`):

```bash
lake env lean -DwarningAsError=true lean/EndToEnd.lean
```

Expected exit code: `0`, `0` warnings, `0` errors, zero `sorry`/`admit`/custom axioms (`130` `#print axioms` checks all strictly within `{propext, Classical.choice, Quot.sound}`).

### 3. LaTeX Manuscript

```bash
cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex && bibtex main && pdflatex -interaction=nonstopmode -halt-on-error main.tex && pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

## Author & Licensing

- **Author:** Yuanhongde Wang ([ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481))
- **Code & Lean Formalization:** [MIT License](LICENSE)
- **Manuscript (`paper/`):** [CC BY 4.0](paper/LICENSE)
