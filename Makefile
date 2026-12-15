.PHONY: verify verify-node paper lean
PYTHON ?= python3
PDFLATEX ?= pdflatex
export SOURCE_DATE_EPOCH = 1797271200
export FORCE_SOURCE_DATE = 1
export TZ = UTC

# About 2 seconds on one core; standard library only.
verify:
	@mkdir -p build
	@$(PYTHON) code/seed_check.py > build/verification.txt
	@cat build/verification.txt
	@diff -u code/checks/expected.txt build/verification.txt
	@echo 'Verification transcript MATCH'

# Optional: the original Node.js check of the same array (Node 18 or later).
verify-node:
	@node code/seed_check.mjs

# Lean 4 formalization: needs elan; downloads the Mathlib cache (several GB), then builds and prints axioms.
lean:
	cd lean && lake exe cache get && lake build PartialHad && lake env lean PartialHadAudit.lean

paper:
	@mkdir -p build
	$(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex
	$(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex
	$(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex
	cp build/main.pdf paper/main.pdf
