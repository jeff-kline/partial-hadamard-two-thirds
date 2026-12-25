# Reproducing the paper

From the repository root run `make verify PYTHON=/path/to/python3`. It needs make and Python 3.9 or later, standard library only, and runs on one core in about 2 seconds. Run Python with assertions enabled (no `-O`); the script refuses to run otherwise.

- [`code/seed_check.py`](code/seed_check.py) checks the $18\times32$ array $E$ of Section 7.1. It checks that all 153 pairs of rows are orthogonal and verifies the certificate of maximality printed in the paper (the combination $c^{\mathsf T}E/16$, its 14 nonzero entries, and that no subset of their absolute values sums to 851). Independently, it compares the distance vectors of all $2^{16}$ first halves with those of all $2^{16}$ second halves and finds that no sign row of length 32 is orthogonal to every row of $E$. A positive control, an array whose second halves repeat its first halves, finds completions with the same test. The output is compared with the [expected transcript](code/checks/expected.txt).
- `make verify-node` runs [`code/seed_check.mjs`](code/seed_check.mjs), the original Node.js check of the same array, which also tests multilinear interpolation of majority at points that need not be signs. That second test belongs to a companion note and is not used in this paper.

Run `make paper` to rebuild [the PDF](paper/main.pdf) with pdfLaTeX (packages geometry, amsmath, amssymb, amsthm, fancyhdr, xcolor, microtype, hyperref), using three passes and a fixed timestamp. Two builds give identical bytes.

The release manifest gives SHA-256 digests of the tracked files. Run `shasum -a 256 -c MANIFEST.sha256` in an extracted candidate to verify them. [Manifest](MANIFEST.sha256)

## Candidate record

The working note from which the paper was prepared is frozen in [`audit/inputs/`](audit/inputs/) with [SHA-256 digests](audit/inputs/FROZEN-2026-12-14.sha256). The reading copy `paper/main.pdf` has SHA-256 `8d85430ae477db83376bf82c28e3b57a077137891813948c67a9bb9015d54c73`. Its title page carries the version DOI and the date of first release, and it has a section "Release history"; the PDF tagged as v1.0.0, without these, has SHA-256 `1a13920004804e67746f4298cb701f1cfced1eb6e9438a42749e458a1ef2891e`, and `make paper` on the Zenodo archive reproduces it.

## Lean formalization

`make lean` builds the Lean 4 project in `lean/` (Lean v4.36.0, Mathlib pinned in `lean/lake-manifest.json`) and prints the axioms of the 20 declarations listed in `lean/PartialHadAudit.lean`. It was not run on the author's laptop (no Lean install, and the Mathlib cache is several gigabytes); the evidence is GitHub Actions run 49448149299 on commit c0ea942 of branch `lean` (merged into `main`; the only later change to `lean/` is the version field of `lean/lakefile.toml`, from 1.1.0 to 1.0.0): build job 2m07s, success, no placeholders, and every listed declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. The statement-fidelity audits are `audit/lean-fidelity-R1.md` and `audit/lean-fidelity-R2.md`.
