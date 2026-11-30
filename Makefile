TECTONIC ?= tectonic
PYTHON ?= python3
SOURCE_DATE_EPOCH ?= 1795996800
export SOURCE_DATE_EPOCH

PAPERS := three-slopes.pdf two-quadratic-three-cycles.pdf orthogonal-cyclotomic-maps.pdf

.PHONY: papers check
papers: $(PAPERS)

%.pdf: %.tex folio-style.tex
	$(TECTONIC) $<

check:
	$(PYTHON) checks/verify_three_slopes.py
	$(PYTHON) checks/verify_cubic_density.py
	$(PYTHON) checks/verify_period_three_splitting.py
	$(PYTHON) checks/verify_orthogonal_maps.py
